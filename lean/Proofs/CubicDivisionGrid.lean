import CubicDivision
import CubicAllmom
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}
set_option maxHeartbeats 1800000

variable [CharP K 2] [Infinite K] [CharP F 2]
    [Algebra (MvPolynomial (Fin 11) F) K] [IsFractionRing (MvPolynomial (Fin 11) F) K]
    {D : EvenStage.Data K 11 8} {w : Fin 8 → F}

theorem remaining_grid (sx : D.x = Family.Cubic.nodes F K)
    (su : D.u = fun i => algebraMap (MvPolynomial (Fin 11) F) K (MvPolynomial.C (w i)))
    (ind : SixColumn.Independent w) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (o : Fin 8) (η : Fin 11 → Fin 8 → Bool) (col : Collapse D o η)
    (J : Extract.Box K 7 8) (sy : Extract.Symm J) (cap : Extract.Support 5 4 3 J)
    (cross : GridCross D J)
    (k : Fin 11 → EvenStage.Tri K 8)
    (fac : ∀ a x y, Extract.val J x (D.x a) y (D.x a) = (x-y)^2 * EvenStage.Tri.value (k a) x y)
    (zero : ∀ i, k i = 0) : J = 0 := by
  have mom : AllTrace D (fun i => switched (D.tournaments adj i) (η i)) :=
    fun _ A cr => allmom D ho adj o η col A cr
  apply remaining sx su mom ind J sy cap cross
  intro i u v
  rw [fac,zero]
  simp [EvenStage.Tri.value]

#print axioms remaining_grid
end
end Harborth.BasePaper.Spoke.Cubic

