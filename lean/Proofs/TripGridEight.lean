import TripHigher
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Witness condition_of_exclusion)

def EightInput (a : ℕ) := ∀ {h}, ¬ Witness a 4 h 2

theorem eight_condition {a : ℕ} (ha : a = 4 ∨ a = 5) (ex : EightInput a)
    (cub : a = 5 → ∀ {h}, ¬ Witness 5 4 h 3) {o} (ho : O o) :
    ConditionI (2*a+1) 8 o := by
  obtain ⟨h,rfl⟩ := oddRep ho
  apply condition_of_exclusion (d:=4) (by omega) (by decide)
  intro L pos _ la ld caps
  rcases (show L = 1 ∨ L = 2 ∨ L = 3 by omega) with rfl|rfl|rfl
  · exact extraction.one (by omega) (by decide)
  · exact ex
  · obtain rfl : a = 5 := by omega
    exact cub rfl

theorem eight_neighbor {k : ℕ} (hk : O k)
    (test : ∀ {o}, O o → ConditionI k 8 o) (n : ℕ) :
    B Good 8 k n ∧ B Good 8 (k+1) n := by
  by_cases low : n ≤ 7
  · constructor <;> rintro w ⟨D,rfl⟩ <;>
      exact (exact_through_seven (by omega)).1.ge.trans (cr_le_count D)
  have mix {e} (he : E e) : B Good 8 k e :=
    s concrete_model (ruleB hk (by decide) he
      (concrete_model.symI (by decide) he hk (seven_condition he hk)) (test (by omega)))
  have step {o} (ho : O o) : B Good 8 (k+1) o := by
    have he : E (k+1) := by constructor <;> omega
    apply r concrete_model
    apply ruleB ho he (by decide)
    · simpa using concrete_model.symI hk (by decide) ho (test ho)
    · exact concrete_model.symI (by decide) he ho (seven_condition he ho)
  rcases show O n ∨ E n by unfold E O; omega with o|e
  · exact ⟨s concrete_model (ruleA hk (by decide) o (test o)),step o⟩
  exact ⟨mix e,d concrete_model (by decide) (by constructor <;> omega) e
    (seven_bound _ _) (by simpa using mix e) (step (by omega))⟩

#print axioms eight_condition
#print axioms eight_neighbor
end Harborth.TripArc
