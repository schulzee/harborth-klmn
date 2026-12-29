import SpokeBasisTensor
import SpokeBasisPoly
import SpokeTransfer
/-! Passing to a polynomial matrix while retaining every actual
incidence and crossing equation and a nonzero constant coefficient. -/
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def termGrid (l m n : ℕ) : Grid (Field3 l m n) l m where
  s := (generic l m n).s
  t := (generic l m n).t
  distinct := by
    rintro (i|j) (i'|j') he
    · exact congrArg Sum.inl ((generic l m n).hs he)
    · exact False.elim (Sum.inl_ne_inr (gen_inj he))
    · exact False.elim (Sum.inr_ne_inl (gen_inj he))
    exact congrArg Sum.inr ((generic l m n).ht he)

def centers (l m n : ℕ) (k : Fin n) := (generic l m n).w k + 1
theorem centers_inj (l m n : ℕ) : Function.Injective (centers l m n) :=
  fun _ _ eq => (generic l m n).hw (add_right_cancel eq)

def PolyZero (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K) : Prop :=
  ∃ F : Index a d h → Index a d h → K[X], (∃ i j, (F i j).coeff 0 ≠ 0) ∧
    (∀ i j, F i j = F j i) ∧ (∀ i, F i i = 0) ∧
    (∀ e f, Meets D e f → ∑ i, ∑ j, F i j * sample G z e i * sample G z f j = 0)

theorem clear_obstruction [CharP (FractionRing K[X]) 2]
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (L : Nodes (FractionRing K[X]) (2*a+1) (2*d) (2*h+1))
    (bad : ¬ Joint L D a d h)
    (scale : Harborth.Upper.Edge (2*a+1) (2*d) (2*h+1) → FractionRing K[X])
    (ev : ∀ e i, algebraMap K[X] (FractionRing K[X]) (sample G z e i) =
      scale e * basis (algebraMap K[X] _ X) (point L e).1 (point L e).2 i) :
    PolyZero D G z := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have ne : φ X ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr X_ne_zero
  obtain ⟨A,hA,sy,di,van⟩ := obstruction L D bad ne
    (fun e i => φ (sample G z e i)) scale ev
  let E := Harborth.Upper.Edge (2*a+1) (2*d) (2*h+1)
  let J := {p : E × E // Meets D p.1 p.2}
  obtain ⟨B,hB,bsy,bdi,h⟩ := clear_matrix A hA sy di
    (fun p : J => sample G z p.val.1) (fun p : J => sample G z p.val.2)
    (fun p => van _ _ p.property)
  exact ⟨B,hB,bsy,bdi,fun e f h' => h ⟨(e,f),h'⟩⟩

#print axioms clear_obstruction
end
end Harborth.BasePaper.Spoke
