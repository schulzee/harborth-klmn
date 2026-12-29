import TwoEven47GridEval
import TwoEven47Final
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap Harborth.Paper1
set_option maxHeartbeats 500000

/-- Sections 6 and 7. Injectivity is needed only for elements with zero diagonal. -/
structure Witness (D : B1 a d) where
  S : Submodule (K a d) (Slot a d)
  caps : S ≤ spanOf (support a d)
  size : a*(a-1)*d*(d-1) + finrank (K a d) (spaceA D 0) +
    ∑ j ∈ Icc 1 (min a d-1), sigma D j ≤ finrank (K a d) S
  tests : ∀ J ∈ S, ∀ L ∈ S, target D (wz a d * J * rev L) = 0
  unique : ∀ J ∈ S, Vanish D J → (∀ i p, J i p i p = 0) → J = 0

theorem dim (w : Witness D) : finrank (K a d) w.S ≤ gridCount D := by
  let e := (ordered D).comp w.S.subtype
  have inj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro J h
    have hv := vanishes (D:=D) (J:=J.val) h
    exact Subtype.ext (w.unique J.val J.property hv (diagonal (w.caps J.property) hv
      (w.tests _ J.property _ J.property)))
  have h := finrank_isotropic_le (pairing D) (nondegenerate D) (range e) (by
    rintro _ ⟨J,rfl⟩ _ ⟨L,rfl⟩
    exact zero_pair (w.caps J.property) (w.caps L.property)
      (w.tests _ J.property _ L.property) (w.tests _ L.property _ J.property))
  rw [finrank_range_of_inj inj,finrank_prod,finrank_pi,Fintype.card_coe,← two_mul] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

theorem grid (ha : 2 ≤ a) (hd : 2 ≤ d) (w : Witness D) :
    (twiceSigma D:ℤ) ≤ 2*excess D := by
  have h := w.size.trans (dim w)
  unfold twiceSigma excess
  rw [show sigma D 0 = 2 * finrank (K a d) (spaceA D 0) by
    unfold sigma; rw [← level_zero D (by omega),two_mul]]
  zify [show 1 ≤ a by omega, show 1 ≤ d by omega] at h
  push_cast
  linarith only [h]

theorem exact_grid (f : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (Witness D)) :
    ExactGrid := by
  intro a d ha hd D
  exact grid ha hd (Classical.choice (f ha hd D))

#print axioms dim
#print axioms grid
#print axioms exact_grid
end
end Harborth.TwoEven47.Grid
