import TripGridReduction
namespace Harborth.TripArc.Low
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Extracts Witness actualSpace condition_of_exclusion)

theorem first (ex : Extracts) : Five :=
  five_condition (fun hd => ex.one (by decide) hd)

theorem second (ex : Extracts) : Six :=
  six_condition (fun ha => ex.one ha (by decide)) (fun ha => ex.two_six ha)

theorem low_bound (ex : Extracts) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (size : x ≤ 6) : B Good x y z := by
  rcases (show x ≤ 4 ∨ x = 5 ∨ x = 6 by omega) with h|rfl|rfl
  · exact family_base.low hx hy hz h
  · exact five_bound (first ex) hy hz
  · exact six_bound (first ex) (second ex) hy hz

theorem through_six (ex : Extracts) {l m n : ℕ} (size : min l (min m n) ≤ 6) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases low : min l (min m n) ≤ 4
  · exact exact_through_four low
  apply exactOfBound drawings (by omega) (by omega) (by omega)
  rcases (show l ≤ 6 ∨ m ≤ 6 ∨ n ≤ 6 by omega) with a|b|c
  · exact low_bound ex (by omega) (by omega) (by omega) a
  · exact s concrete_model (low_bound ex (by omega) (by omega) (by omega) b)
  · exact r concrete_model (low_bound ex (by omega) (by omega) (by omega) c)

def Higher : Prop :=
  ∀ {a d h L : ℕ}, 3 ≤ a → a ≤ h → 4 ≤ d → 2 ≤ L → L < a → L < d →
    (L+1 < a ∨ L+1 < d) →
    ∀ (D : Stars (2*a+1) (2*d) (2*h+1)) i j, actualSpace D i j L = ⊥

theorem sorted_condition (ex : Extracts) (hi : Higher) {x e y}
    (ox : O x) (ee : E e) (oy : O y) (le : x ≤ y) : ConditionI x e y := by
  by_cases low : x ≤ 3
  · exact small_condition ox low ee oy
  obtain ⟨a,rfl⟩ := oddRep ox
  obtain ⟨d,rfl⟩ := evenRep ee
  obtain ⟨h,rfl⟩ := oddRep oy
  apply condition_of_exclusion (by omega) (by omega)
  intro L pos _ la ld caps w
  by_cases l : L = 1
  · subst L
    exact ex.one (by omega) (by omega) w
  by_cases small : d+1 = 3
  · have s : L = 2 := by omega
    have e : d = 2 := by omega
    subst d L
    exact ex.two_six (by omega) w
  obtain ⟨D,i,j,ne⟩ := ex (by omega) (by omega) w
  exact ne (hi (by omega) (by omega) (by omega) (by omega) la ld caps D i j)

theorem all_condition (ex : Extracts) (hi : Higher) : AllI ConditionI := by
  intro x e y ox ee oy
  rcases le_total x y with a|a
  · exact sorted_condition ex hi ox ee oy a
  · exact concrete_model.symI oy ee ox (sorted_condition ex hi oy ee ox a)

#print axioms through_six
#print axioms all_condition
end Harborth.TripArc.Low
