import TripThreeRules
import SpokeOne
import TripSmall

/-! The three-vertex part. Theorems with an even part are independent of
the all-odd face argument. Rule C alone suffices to complete the family. -/
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
variable {x e o l m n : ℕ}

theorem small_condition (hx : O x) (hs : x ≤ 3) (he : E e) (ho : O o) :
    ConditionI x e o := by
  obtain ⟨d,rfl⟩ := evenRep he
  obtain ⟨h,rfl⟩ := oddRep ho
  rcases show x = 1 ∨ x = 3 by omega with rfl|rfl
  · exact Spoke.condition_one h d
  · exact Spoke.one_condition (d+1) h (Nat.succ_pos d)

theorem small_odd_even_bound (hx : O x) (hs : x ≤ 3) (hm : 0 < m) (hn : 0 < n)
    (even : m % 2 = 0 ∨ n % 2 = 0) : B Good x m n := by
  by_cases a : E m
  · by_cases b : E n
    · exact ruleB hx a b (small_condition hx hs b (by omega)) (small_condition hx hs a (by omega))
    exact ruleA hx a (by unfold E at b; omega) (small_condition hx hs a (by unfold E at b; omega))
  have b : E n := ⟨hn,even.resolve_left fun he => a ⟨hm,he⟩⟩
  have c : O m := by unfold E at a; omega
  intro w g
  rw [H_comm_12,H_comm_13,H_comm_12]
  exact ruleA hx b c (small_condition hx hs b c) w (swap (rev (swap g)))

theorem k3mn_even (m n : ℕ) (even : m % 2 = 0 ∨ n % 2 = 0) :
    cr 3 m n = H 3 m n ∧ Upper.rectilinear 3 m n = H 3 m n := by
  by_cases low : min 3 (min m n) ≤ 2
  · exact exact_through_two low
  exact exactOfBound drawings (by decide) (by omega) (by omega)
    (small_odd_even_bound (by decide) (by decide) (by omega) (by omega) even)

theorem k3mn_of_c (c : RuleC) (m n : ℕ) :
    cr 3 m n = H 3 m n ∧ Upper.rectilinear 3 m n = H 3 m n := by
  by_cases low : min 3 (min m n) ≤ 2
  · exact exact_through_two low
  by_cases even : m % 2 = 0 ∨ n % 2 = 0
  · exact k3mn_even m n even
  exact exactOfBound drawings (by decide) (by omega) (by omega)
    (c (by decide) (by omega) (by omega) (by omega)
      (small_condition (by decide) (by decide) (by constructor <;> omega) (by omega)))

/-- Include the other positions of the part of size three. -/
private theorem through_three (h : min l (min m n) ≤ 3)
    (ok : ∀ i j, (i = m ∧ j = n ∧ l = 3) ∨ (i = l ∧ j = n ∧ m = 3) ∨
      (i = m ∧ j = l ∧ n = 3) → cr 3 i j = H 3 i j) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases low : min l (min m n) ≤ 2
  · exact exact_through_two low
  suffices b : cr l m n = H l m n from
    ⟨b, le_antisymm (Upper.rectilinear_le _ _ _) (b.ge.trans (cr_le_rectilinear _ _ _))⟩
  rcases show l = 3 ∨ m = 3 ∨ n = 3 by omega with rfl|rfl|rfl
  · exact ok _ _ (by simp)
  · rw [cr_swap,H_comm_12]
    exact ok _ _ (by simp)
  · rw [cr_rev,H_comm_13]
    exact ok _ _ (by simp)

theorem exact_through_three_even (h : min l (min m n) ≤ 3)
    (e : l % 2 = 0 ∨ m % 2 = 0 ∨ n % 2 = 0) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  through_three h fun i j eq => (k3mn_even i j (by omega)).1

theorem exact_through_three_of_c (c : RuleC) (h : min l (min m n) ≤ 3) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  through_three h fun i j _ => (k3mn_of_c c i j).1

#print axioms k3mn_even
#print axioms k3mn_of_c
#print axioms exact_through_three_even
#print axioms exact_through_three_of_c
end Harborth.TripArc
