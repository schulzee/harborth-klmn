import TripEightTwelve
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Witness condition_of_exclusion)

def RowNine (e : ℕ) := ∀ {o}, O o → ConditionI 9 e o

theorem row_nine {d} (hd : 4 ≤ d)
    (two : ∀ {h}, ¬ Witness 4 d h 2)
    (three : ∀ {h}, ¬ Witness 4 d h 3) : RowNine (2*d) := by
  intro o ho
  obtain ⟨h,rfl⟩ := oddRep ho
  apply condition_of_exclusion (a:=4) (by decide) (by omega)
  intro L pos _ la ld _
  rcases (show L = 1 ∨ L = 2 ∨ L = 3 by omega) with rfl|rfl|rfl
  · exact extraction.one (by decide) (by omega)
  · exact two
  · exact three

theorem from_cr {x y z : ℕ} (h : cr x y z = H x y z) : B Good x y z := by
  rintro w ⟨D,rfl⟩
  exact h.ge.trans (cr_le_count D)

theorem earlier : Earlier Good where
  eight h u _ := from_cr (k8_to_ten h u _).1
  nine o := from_cr (k99_odd o).1

theorem inputs (ten : RowNine 10) (twelve : RowNine 12) : Inputs Good ConditionI where
  small _ _ _ size := from_cr (exact_through_seven (by omega)).1
  seven he _ ho _ := seven_condition he ho
  eight ho _ := eleven_eight ho
  ten ho _ := ten ho
  twelve ho := twelve ho

theorem census_of_tests (ten : RowNine 10) (twelve : RowNine 12)
    {x y z : ℕ} (size : x+y+z ≤ 31) :
    cr x y z = H x y z ∧ Upper.rectilinear x y z = H x y z := by
  by_cases low : min x (min y z) ≤ 7
  · exact exact_through_seven low
  exact through31 concrete_model (inputs ten twelve) drawings earlier
    (by omega) (by omega) (by omega) size

#print axioms row_nine
#print axioms census_of_tests
end Harborth.TripArc
