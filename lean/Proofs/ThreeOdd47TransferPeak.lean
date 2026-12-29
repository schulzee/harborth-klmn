import ThreeOdd47TransferReflect

/-! R96 §9.3. The remaining reflected term equals the direct endpoint. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem cap_zero_one (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hd : First.DoneX G S) {n : ℕ} (hn : 1 ≤ n) (hn' : n+2 ≤ 2*b) :
    phi G S (cap a b 1 (n+1)) = phi G S (cap a b 0 n) := by
  let y := n-b
  let t := min n b
  let p : Index := ⟨0,a-1,y,a-2,t⟩
  have k : p.ok a b := by simp only [Index.ok,box,p,y,t]; omega
  have z := cap_value hb H k (by simp only [Index.D,p]; omega)
  rw [show p.i+(a-1-p.s)=1 by unfold p; simp only; omega,
    show p.n+(a-1-p.s)=n+1 by simp only [p,Index.n,y,t]; omega] at z
  rw [← z]
  have eq := hd.2 0 a le_rfl (a-2) (by omega) t (by unfold t; omega) y (by unfold y; omega)
  rw [First.shift_zero,First.shift_zero,← System.r] at eq
  apply CharTwo.add_eq_zero.mp
  simp only [phi,p,cap,Nat.add_zero]
  rw [← map_add]
  convert eq using 2
  change xi * S.r 0 * mono (a-1) y (a-2) t + xi * S.r 0 * mono (a-2) y (a-1) t =
    (mono a y (a-2) t + mono (a-2) y a t) * S.r 0
  rw [show a-1=a-2+1 by omega]
  conv_rhs =>
    enter [1,1]
    rw [show (mono a y (a-2) t : Poly a b) = mono (a-2+1+1) y (a-2) t by
      congr 1; omega]
  conv_rhs =>
    enter [1,2]
    rw [show (mono (a-2) y a t : Poly a b) = mono (a-2) y (a-2+1+1) t by
      congr 1; omega]
  simp only [mono,xi,pow_succ]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

def peakMark (G : B1 a b 1) (S : System a b) (i u w x s n : ℕ) : K a b :=
  if u+1=i ∧ x+2*i=a ∧ s+1=a then phi G S (cap a b 0 (n+2*w+1)) else 0

theorem peak_mark (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :
    peak G S i u w f = mark (peakMark G S i u w) f := by
  unfold peak F
  induction f using by_mono with
  | h x y s t =>
    rw [onMono_apply,mark_mono,peakMark]
    split
    · rfl
    · simp
  | z => simp
  | add _ _ i j => simp only [map_add,mul_add,i,j]
  | scale _ _ i => simp only [map_smul,mul_smul_comm,i]

theorem reflected : ReflectedGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw' kill
  rw [left_zero ha hb p.kind h.1 hi hu hw' kill,zero_add,
    right_shadow hb p.kind hi hu hw' kill,mark_W,peak_mark,← mark_py (peakMark G S i u w)]
  have m := py_mem p.kind h.1 ha (2*i)
  generalize py 0 (S.r (2*i)) = f at m ⊢
  induction m using Submodule.span_induction with
  | mem f k =>
    obtain ⟨x,y,s,t,r,rfl⟩ := k
    rw [mark_mono,mark_mono,shadow,peakMark]
    split
    · rw [if_pos (by omega)]
      rw [show 0+(a-1-(x+2*u)) = 1 by omega,
        show y+t+1+0+2*w+(a-1-(x+2*u)) = y+t+2*w+1+1 by omega]
      exact cap_zero_one ha hb p.kind h (by omega) (by omega)
    · rw [if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ k l => rw [map_add,map_add,k,l]
  | smul _ _ _ k => rw [map_smul,map_smul,k]

#print axioms reflected

end
end Harborth.ThreeOdd47.Slot.Transfer
