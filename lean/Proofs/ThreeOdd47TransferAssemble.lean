import ThreeOdd47TransferProduct
import ThreeOdd47TransferDivide
import ThreeOdd47Swap

/-! R96 §§8–10. The exact input to the two-sided transfer. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open First
theorem square_of_products (mask : MaskGoal) (direct : DirectGoal) (sum : SumGoal)
    (reflected : ReflectedGoal) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : B1 a b 1) (S : System a b) (p : Prepared G S) (h : DoneX G S) : Square G S := by
  intro i u w hi hu hw hw' kill g hg y hy t ht
  have eq := direct ha hb G S p h i u w hi hu hw hw'
  rw [mask ha hb G S p h i u w hi hu hw hw',
    sum ha hb G S p h i u w hi hu hw hw' kill,
    reflected ha hb G S p h i u w hi hu hw hw' kill] at eq
  have z : sq G S i u w = 0 := add_right_cancel (eq.symm.trans (zero_add _).symm)
  have r : M G (xi * (mono 0 1 0 0 * (mono u w 0 0 * S.A.r i)^2 +
      mono 0 0 0 1 * (mono u w 0 0 * S.B.r i)^2)) = 0 := by
    unfold sq at z
    convert z using 2
    simp [mono,L,pow_mul]; ring
  have k := derivative_zero r (basic_B p.kind hu.le hw'.le) a le_rfl g hg.le t ht y hy
  rw [System.r,mul_add]
  exact k

theorem transfer (first : First.Goal) (mask : MaskGoal) (direct : DirectGoal)
    (sum : SumGoal) (reflected : ReflectedGoal) : TransferGoal := by
  have half : ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
      Prepared G S → eta ∣ S.J ∧ PositiveX G S := by
    intro a b ha hb G S p
    have h := first ha hb G S p
    exact ⟨h.1,positive hb p.kind h (square_of_products mask direct sum reflected ha hb G S p h)⟩
  intro a b ha hb G S p
  obtain ⟨hy,x⟩ := half ha hb G S p
  obtain ⟨hx,y⟩ := swap half ha hb G S p
  exact division ha hb p.kind hx hy x y

#print axioms square_of_products
#print axioms transfer
end
end Harborth.ThreeOdd47.Slot.Transfer
