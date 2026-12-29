import TripTopOrder
namespace Harborth.TripArc.Low
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Extracts Witness actualSpace condition_of_exclusion)

def HigherTests : Prop :=
  ∀ {a d h L : ℕ}, 4 ≤ a → a ≤ h → 4 ≤ d → 2 ≤ L → L < a → L < d →
    (L+1 < a ∨ a+2 ≤ d) →
    ∀ (D : Stars (2*a+1) (2*d) (2*h+1)) i j, actualSpace D i j L = ⊥

theorem sorted_higher (hi : HigherTests) {x e y}
    (ox : O x) (ee : E e) (oy : O y) (le : x ≤ y) : ConditionI x e y := by
  by_cases low : x ≤ 3
  · exact small_condition ox low ee oy
  by_cases seven : x = 7
  · subst x; exact seven_condition ee oy
  obtain ⟨a,rfl⟩ := oddRep ox
  obtain ⟨d,rfl⟩ := evenRep ee
  obtain ⟨h,rfl⟩ := oddRep oy
  apply condition_of_exclusion (by omega) (by omega)
  intro L pos _ la ld caps w
  by_cases l : L = 1
  · subst L
    exact extraction.one (by omega) (by omega) w
  by_cases small : d+1 = 3
  · have s : L = 2 := by omega
    have e : d = 2 := by omega
    subst d L
    exact extraction.two_six (by omega) w
  obtain ⟨D,i,j,ne⟩ := extraction (by omega) (by omega) w
  have top : L+1 < a ∨ a+2 ≤ d+1 := or_iff_not_imp_left.mpr fun bad => w.top (by omega)
  exact ne (hi (by omega) (by omega) (by omega) (by omega) la ld top D i j)

theorem all_higher (hi : HigherTests) : AllI ConditionI := by
  intro x e y ox ee oy
  rcases le_total x y with a|a
  · exact sorted_higher hi ox ee oy a
  · exact concrete_model.symI oy ee ox (sorted_higher hi oy ee ox a)

theorem harborth (hi : HigherTests) (l m n : ℕ) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases low : min l (min m n) ≤ 7
  · exact exact_through_seven low
  exact harborth_of_condition (all_higher hi) (by omega) (by omega) (by omega)

#print axioms harborth
#print axioms all_higher
end Harborth.TripArc.Low
