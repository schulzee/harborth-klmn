import ThreeOdd47DeficitSplit
namespace Harborth.ThreeOdd47.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

theorem level (h : Data G S i u w) (hy : eta ∣ S.J) (hj : j+1+k=2*i) :
    F G S (j+1) (L u w * d S k) =
      left G S i u w (j+1) k (S.r k) + left G S i u w j (k+1) (S.r (k+1)) + err G S u w j k := by
  rw [← left_e G S h.H,← right_e G S h.ha h.H hy]
  have p := congrArg₂ (· + ·) (split_A h hj (A_mem h.H k)) (split_B h hj (B_mem h.H k))
  simp only [F,d,e,map_add,mul_add,extra,err] at *
  rw [p]
  abel

theorem endpoint (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :
    left G S i u w 0 (2*i) f = peak G S i u w f := by
  induction f using by_mono with
  | h x y s t =>
    rw [left,mark_mono,peak,onMono_apply]
    split
    · rfl
    simp [F]
  | z => simp [peak,F]
  | add f g h k =>
    simp only [peak,F,map_add,mul_add] at *
    rw [h,k]
  | scale c f h =>
    simp only [peak,F,map_smul,mul_smul_comm] at *
    rw [h]

theorem telescope {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (n : ℕ) :
    ∑ j ∈ range n, (f (j+1) + f j) = f 0 + f n := by
  induction n with
  | zero => rw [CharTwo.add_self_eq_zero]; simp
  | succ n h =>
    rw [sum_range_succ,h,add_assoc,add_comm (f (n+1)),← add_assoc (f n),
      CharTwo.add_self_eq_zero,zero_add]

theorem sum_goal : SumGoal := by
  intro a b ha hb G S hs first i u w _ hu pos hw kill
  let f (j : ℕ) := left G S i u w j (2*i-j) (S.r (2*i-j))
  have h : Data G S i u w := ⟨ha,hb,hs.kind,kill,hu,hw,pos⟩
  have t : ∑ j ∈ range (2*i), err G S u w j (2*i-(j+1)) = 0 := by
    apply mirror
    intro j k h
    rw [show 2*i-(j+1)=k by omega,show 2*i-(k+1)=j by omega]
    exact err_sym ha hs.kind u w j k
  calc
    _ = ∑ j ∈ range (2*i), (f (j+1) + f j + err G S u w j (2*i-(j+1))) := by
      refine sum_congr rfl fun j hj => ?_
      have m := mem_range.mp hj
      rw [level h first.1 (by omega)]
      unfold f
      rw [show 2*i-(j+1)+1=2*i-j by omega]
    _ = _ := by
      rw [sum_add_distrib,t,telescope,add_zero]
      unfold f
      rw [Nat.sub_self,left_zero G S hs.kind,add_zero,Nat.sub_zero,endpoint]

#print axioms sum_goal
end
end Harborth.ThreeOdd47.Slot.Transfer.Deficit
