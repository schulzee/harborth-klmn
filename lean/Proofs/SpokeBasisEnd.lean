import SpokeBasisClear
import SpokeTransferSample
/-! Complete triangular-basis reduction of §4 for the actual Condition I
matrix. We clear denominators in a rational function field, so all
coefficient extractions take place in a polynomial ring. -/
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ}

theorem polynomial_obstruction (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (bad : ¬ Joint (generic (2*a+1) (2*d) (2*h+1)) D a d h) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K)
      (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K),
      (∀ i, G.s i ≠ 0) ∧ (∀ j, G.t j ≠ 0) ∧ Function.Injective z ∧
      ∃ F : Index a d h → Index a d h → K[X], (∃ i j, (F i j).coeff 0 ≠ 0) ∧
        (∀ i j, F i j = F j i) ∧ (∀ i, F i i = 0) ∧
        (∀ e f, Meets D e f → ∑ i, ∑ j, F i j * sample G z e i * sample G z f j = 0) := by
  let N := generic (2*a+1) (2*d) (2*h+1)
  let G := termGrid (2*a+1) (2*d) (2*h+1)
  let z := centers (2*a+1) (2*d) (2*h+1)
  let ch := charTwo (2*a+1) (2*d) (2*h+1)
  let cp := spoke_charTwo (2*a+1) (2*d) (2*h+1)
  obtain ⟨L,hs,ht,hw,hl⟩ := lift_spoke D bad
  obtain ⟨scale,ev⟩ := Pencil.spoke_sample G z L hs ht hw
  exact ⟨_,inferInstance,ch,Pencil.infinite (by omega),G,z,N.ns,N.nt,centers_inj _ _ _,
    clear_obstruction D G z L hl scale ev⟩

#print axioms polynomial_obstruction
end
end Harborth.BasePaper.Spoke
