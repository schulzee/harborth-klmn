import EightWeightRoots
import EightSquareMoment
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000
open Harborth.BasePaper.Spoke.Seven Harborth.PoleCoefficients

theorem weighted_primary [CharP K 2] (D : Data K (2*m+1) 8) (J : Arr K m) (hm : 4 ≤ m)
    (fit : Fits D J) (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    (T : Finset (Fin 8)) (ht : T.card ≤ 5) (Q : Fin 8 → Tri K (2*m+1))
    (hq : ∀ i ∉ T, Tri.Sym (Q i) ∧ Tri.Bound (Q i) ∧ Tri.Width m (Q i) ∧
      ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value (Q i) s y)
    (eq : ∑ i, weight D.u T i * localSq D.x (columnTour (d:=4) D adj i) (Q i) = 0) :
    primary J = 0 :=
  weighted_roots D ind T ht _ J (Square.top D J hm) fit.strip_top _ Q
    (fun i hi => ⟨(hq i hi).1,(hq i hi).2.2.1⟩) (fun i hi => (hq i hi).2.2.2) eq

#print axioms weighted_primary
end
end Harborth.EvenStage.Eight
