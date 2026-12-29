import TripCensus
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil

theorem catalog_of_ten (test : RowNine 10) : Catalog ConditionI where
  five := Low.first extraction
  seven he _ ho := seven_condition he ho
  six := Low.second extraction
  eight hr o := by
    rcases hr with rfl|rfl
    · exact nine_eight o
    · exact eleven_eight o
  ten := test

def Both (x y z v : ℕ) := cr x y z = v ∧ Upper.rectilinear x y z = v

theorem last_of_ten (test : RowNine 10) {o} (ho : O o) :
    Both 9 9 o (H 9 9 o) ∧ Both 9 10 o (H 9 10 o) ∧
    Both 9 11 o (H 9 11 o) ∧ Both 10 10 o (H 10 10 o) := by
  obtain ⟨a,b,c,d⟩ := Harborth.Chain.last concrete_model (catalog_of_ten test) ho
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply exactOfBound drawings (by decide) (by decide) (by omega); assumption

theorem numbers_of_ten (test : RowNine 10) :
    Both 9 9 10 3136 ∧ Both 9 10 10 3640 ∧ Both 10 10 10 4200 := by
  have C := catalog_of_ten test
  have p := (Harborth.Chain.last concrete_model C (o:=9) (by decide)).2.1
  have q : B Good 9 10 10 := ruleB (by decide) (by decide) (by decide)
    (test (by decide)) (test (by decide))
  exact ⟨exactOfBound drawings (by decide) (by decide) (by decide) (t concrete_model p),
    exactOfBound drawings (by decide) (by decide) (by decide) q,
    exactOfBound drawings (by decide) (by decide) (by decide) (tenCube concrete_model C)⟩

#print axioms catalog_of_ten
#print axioms last_of_ten
#print axioms numbers_of_ten
end Harborth.TripArc
