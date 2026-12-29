import ThreeOdd47FirstColumn

/-! R96 (8.6). The high total y-degrees use all 2b+1 moments. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b} {H : Lift G S ∨ Central G S}

def lower : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x < s then mono x y s t else 0

def equal : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x = s then mono x y s t else 0

theorem split_polynomial (f : Poly a b) :
    f = lower f + rho (lower (rho f)) + equal f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [rho_mono,lower,equal,onMono_apply]
    rcases lt_trichotomy x s with l|e|g
    · rw [if_pos l,if_neg l.not_gt,if_neg l.ne,map_zero,add_zero,add_zero]
    · simp [e]
    · rw [if_neg g.not_gt,if_pos g,if_neg g.ne',rho_mono,zero_add,add_zero]
  | z => simp
  | add f g i k =>
    simp only [map_add]
    apply Eq.trans (congrArg₂ (· + ·) i k)
    ac_rfl
  | scale c f i =>
    simp only [map_smul,← smul_add]
    exact congrArg (c • ·) i

def under (a : ℕ) : Pred := fun x _ s t => x+s ≤ 2*a ∧ t=0

theorem lower_mem {P : Pred} (h : f ∈ span a b P) : lower f ∈ span a b P := by
  apply span_map _ h
  intro x y s t m
  rw [lower,onMono_apply]
  split
  · exact mono_mem m
  exact Submodule.zero_mem _

theorem Valid.equal_zero (v : Valid H j) (h : f ∈ span a b (under a)) :
    fold (col G) (term H j * equal f) = 0 := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    rw [equal,onMono_apply]
    split
    · next e =>
      subst s
      unfold under at p
      rw [p.2,show (mono x y x 0 : Poly a b) = mono x 0 x 0 * mono 0 y 0 0 by simp [mono_mul],
        ← mul_assoc]
      apply col_extend
      intro i hi
      have u := v.tests x (by omega) x (by omega) (min i b) (by omega) (i-b) (by omega)
      rw [show min i b + (i-b) = i by omega,CharTwo.add_self_eq_zero,zero_mul,map_zero] at u
      simpa only [mul_assoc,mono_mul,Nat.add_zero,Nat.zero_add] using u
    · simp
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,mul_add,map_add,i,k,zero_add]
  | smul _ _ _ i => rw [map_smul,mul_smul_comm,map_smul,i,smul_zero]

theorem Valid.symmetric_vanish (v : Valid H j) (h : f ∈ span a b (under a)) (s : rho f = f) :
    fold (col G) (term H j * f) = 0 := by
  have m : term H j * lower f ∈ span a b (small a) :=
    span_mul (line H j).property (lower_mem h) (by unfold bounds under small; intros; omega)
  have u := col_symm G m (show xi ∣ term H j from ⟨_,v.eq⟩) v.symm
  conv_lhs => enter [2,2]; rw [split_polynomial f,s]
  rw [mul_add,mul_add,map_add,map_add,v.equal_zero h,u,CharTwo.add_self_eq_zero,zero_add]

set_option maxHeartbeats 800000 in
theorem Valid.diagonal_moment (v : Valid H j) (i : ℕ) :
    fold diagK (X 0 * mono 0 i 0 0 * (term H (j+1))^2) = 0 := by
  let Y : Poly a b := mono 0 i 0 0
  let K' := term H (j+1)
  have hK : K' ∈ span a b (bounds a b (j+1)) := (line H (j+1)).property
  have hY : Y ∈ span a b (fun x _ s t => x=0 ∧ s=0 ∧ t=0) := mono_mem ⟨rfl,rfl,rfl⟩
  have rY : rho Y = Y := rho_mono _ _ _ _
  have rK : rho K' = K' := v.next_symm
  have z := v.symmetric_vanish (span_mul hY hK (by unfold bounds under; intros; omega))
    (by rw [map_mul,rY,rK])
  have m : X 0 * Y * K'^2 ∈ span a b (small a) := by
    have x : (X 0 : Poly a b) ∈ span a b (fun x _ s _ => x+s = 1) := by
      simpa [mono] using (mono_mem (a:=a) (b:=b) (P:=fun x _ s _ => x+s=1)
        (x:=1) (y:=0) (s:=0) (t:=0) rfl)
    have ny : X 0 * Y ∈ span a b (fun x _ s _ => x+s = 1) := span_mul x hY (by intros; omega)
    rw [sq]
    apply span_mul ny
      (span_mul (R:=fun x _ s _ => x+s+2 < 4*a) hK hK (by unfold bounds; intros; omega))
    unfold small; intros; omega
  rw [← col_sum G m,← map_add,map_mul rho,map_mul rho,map_pow rho,rY,rK,
    show rho (X 0 : Poly a b) = X 2 by simp [rho,rename_X],← add_mul,← add_mul]
  rw [v.eq] at z
  convert z using 2
  unfold xi K' Y
  ring

#print axioms Valid.symmetric_vanish
#print axioms Valid.diagonal_moment
end
end Harborth.ThreeOdd47.Slot.First
