import Even47Phi

namespace Harborth.Even47
open Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {k : ℕ}
theorem phi_row (hk : 2 ≤ k) {w : A k → K} (hw : Function.Injective w)
    (f : A k → K) : phi w (fun p _ => f p) = 0 := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro p _
  let b := j.2.val + i.1.val
  have h : b+2 < Fintype.card (A k) := by
    rw [Fintype.card_fin]
    unfold b
    omega
  have z (t : ℕ) (ht : t+1 < Fintype.card (A k)) :
      ∑ q, weight w q * w q ^ t = 0 := by
    rw [power hw t (by omega), if_neg (by omega)]
  let c := f p * weight w p * w p ^ (j.1.val + i.2.val)
  calc
    _ = ∑ q, (c * w p * (weight w q * w q ^ b) +
        c * (weight w q * w q ^ (b+1))) := by
      apply sum_congr rfl
      intro q _
      unfold b c
      ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, z b (by omega), z _ h]; ring

theorem phi_free (hk : 2 ≤ k) {w : A k → K} (hw : Function.Injective w)
    (f g : A k → K) : phi w (fun p q => f p + g q) = 0 := by
  rw [show (fun p q => f p + g q) = (fun p _ => f p) + (fun _ q => g q) from rfl,
    phi_add, phi_row hk hw, zero_add]
  exact (phi_swap w (fun q _ => g q)).trans (by rw [phi_row hk hw, Matrix.transpose_zero])

#print axioms phi_free
end
end Harborth.Even47
