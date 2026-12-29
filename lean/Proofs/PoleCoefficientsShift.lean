import PoleCoefficientsSplit
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

def block (d f e g h p q : ℕ) (t w u s v y : K) :=
  u^f*s^e*(1+t*s)^drop d f * (s+w)^p * v^g*y^h*(1+t*y)^drop d g * (y+w)^q -
  u^g*s^h*(1+t*s)^drop d g * (s+w)^q * v^f*y^e*(1+t*y)^drop d f * (y+w)^p

lemma block_mem (t w : K) {f e g h p q : ℕ} (b : eligible a d L f (e+p) g (h+q)) :
    block d f e g h p q t w ∈ span a d L t := by
  induction p generalizing e with
  | succ p ih =>
    have eq : block d f e g h (p+1) q t w =
        block d f (e+1) g h p q t w + w • block d f e g h p q t w := by
      funext u s v y; simp only [block,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ]; ring
    rw [eq]
    exact Submodule.add_mem _ (ih (by unfold eligible Allowed Fits at b ⊢; omega))
      (Submodule.smul_mem _ w (ih (by unfold eligible Allowed Fits at b ⊢; omega)))
  | zero =>
    induction q generalizing h with
    | zero =>
      have eq : block d f e g h 0 0 t w = normalized d f e g h t := by
        funext u s v y; simp [block,normalized]
      rw [eq]; exact normal_mem t b
    | succ q ih =>
      have eq : block d f e g h 0 (q+1) t w =
          block d f e g (h+1) 0 q t w + w • block d f e g h 0 q t w := by
        funext u s v y; simp only [block,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ]; ring
      rw [eq]
      exact Submodule.add_mem _ (ih (by unfold eligible Allowed Fits at b ⊢; omega))
        (Submodule.smul_mem _ w (ih (by unfold eligible Allowed Fits at b ⊢; omega)))

def shiftRows (w : K) (W : Func K) : Func K := fun u s v y => W u (s+w) v (y+w)

lemma shift_atom (t : K) (ht : t ≠ 0) (z : Atom a d L)
    (hz : z.val.1.2.val ≤ a ∧ z.val.2.2.val ≤ a) :
    shiftRows t⁻¹ (alt z) ∈ span a d L t := by
  let f := z.val.1.1.val
  let e := z.val.1.2.val
  let g := z.val.2.1.val
  let h := z.val.2.2.val
  have cap := z.property
  simp only [orig,caps] at cap
  have le : drop d f ≤ e := by unfold drop f e; omega
  have lh : drop d g ≤ h := by unfold drop g h; omega
  have fit : eligible a d L f (0+(e-drop d f)) g (0+(h-drop d g)) := by
    unfold eligible Allowed Fits
    unfold f e g h drop at *; omega
  have eq : shiftRows t⁻¹ (alt z) = (t⁻¹ ^ drop d f * t⁻¹ ^ drop d g) •
      block d f 0 g 0 (e-drop d f) (h-drop d g) t t⁻¹ := by
    funext u s v y
    have tr (b : K) (k p : ℕ) (hk : k ≤ p) :
        (b+t⁻¹)^p = t⁻¹ ^ k * (1+t*b)^k * (b+t⁻¹)^(p-k) := by
      rw [← mul_pow,show t⁻¹*(1+t*b)=b+t⁻¹ by field_simp; ring,← pow_add,Nat.add_sub_of_le hk]
    change u^f*(s+t⁻¹)^e*(v^g*(y+t⁻¹)^h) - u^g*(s+t⁻¹)^h*(v^f*(y+t⁻¹)^e) = _
    rw [tr s _ _ le,tr y _ _ lh,tr s _ _ lh,tr y _ _ le]
    simp only [Pi.smul_apply,smul_eq_mul,block,pow_zero]; ring
  rw [eq]; exact Submodule.smul_mem _ _ (block_mem _ _ fit)

lemma shift_exists (t : K) (ht : t ≠ 0) (J : Coeff K a d L) (h : Low J) :
    ∃ c : Shape a d L → K, family t c = shiftRows t⁻¹ (eval J) := by
  have eq : shiftRows t⁻¹ (eval J) = ∑ z, J z • shiftRows t⁻¹ (alt z) := by
    funext u s v y; simp [shiftRows,eval,Finset.sum_apply]
  have mem : shiftRows t⁻¹ (eval J) ∈ span a d L t := by
    rw [eq]
    apply Submodule.sum_mem
    intro z _
    by_cases hz : J z = 0
    · simp [hz]
    exact Submodule.smul_mem _ _ (shift_atom _ ht z (h z hz))
  exact (Submodule.mem_span_range_iff_exists_fun K).mp mem
end
end Harborth.PoleCoefficients
