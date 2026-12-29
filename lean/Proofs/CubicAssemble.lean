import CubicExtract
import SevenDivideDeriv

/-! Keep the two coefficient-field descriptions synchronized while the
moment and division arguments use different presentations. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {h m n : ℕ}
set_option maxHeartbeats 1600000
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
variable [CharP K 2] {E : EvenStage.Data K 11 8} {C : Coeff K 5 4 3}
  {J : Extract.Box K 7 8} {w : K} {η : Fin 11 → Fin 8 → Bool}

lemma Ready.trace (r : Ready E C J w η) :
    (E.along (root 0 0)).RowTrace (a:=5) (d:=4) r.adj (EvenStage.eval C) :=
  E.odd_trace (a:=5) (d:=4) 0 0 r.ind r.orth r.adj r.mem

lemma Ready.cols (r : Ready E C J w η) : SixColumn.Independent E.u :=
  Seven.joint_columns r.ind

def correctedTour (r : Ready E C J w η) (i : Fin 11) :=
  switched (E.tournaments r.adj i) (η i)

variable [Infinite K]

theorem finish (F : Type) [Field F] [CharP F 2]
    [Algebra (MvPolynomial (Fin 11) F) K] [IsFractionRing (MvPolynomial (Fin 11) F) K]
    {u : Fin 8 → F} (r : Ready E C J w η)
    (sx : E.x = Family.Cubic.nodes F K)
    (su : E.u = fun i => algebraMap (MvPolynomial (Fin 11) F) K (MvPolynomial.C (u i)))
    (ind : SixColumn.Independent u)
    (k : Fin 11 → EvenStage.Tri K 8)
    (fac : ∀ a x y, EvenStage.eval C x (E.x a) y (E.x a) = (x-y)^2 * EvenStage.Tri.value (k a) x y)
    (kill : (∀ α β, α+β ≤ 6 → (∑ i, lagrangeWeight E.x i ^ 2 *
       test3 E.u (correctedTour r i) (k i) α β) = 0) →
      (∀ i j, (∑ a, lagrangeWeight E.x a * E.x a * k a i j) = 0) → ∀ i, k i = 0) :
    False := by
  have eq (a x y) : Extract.val J x (E.x a) y (E.x a) =
      (x-y)^2 * EvenStage.Tri.value (k a) x y := by rw [r.repr,fac]
  apply r.nz
  refine remaining_grid (D:=E) sx su ind r.orth r.adj 0 η r.col J r.sy r.cap r.cross k eq ?_
  exact kill (allmom_k E r.orth r.adj 0 η r.col J r.cap r.cross k eq) (kmom E J r.cap k eq)
#print axioms finish
end
end Harborth.BasePaper.Spoke.Cubic
