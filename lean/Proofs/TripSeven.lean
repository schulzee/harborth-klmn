import SevenIncidenceEnd

namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil

theorem seven_condition {e o} (he : E e) (ho : O o) : ConditionI 7 e o := by
  obtain ⟨d,rfl⟩ := evenRep he
  obtain ⟨h,rfl⟩ := oddRep ho
  exact Spoke.Seven.condition (by omega)

theorem k7mn (m n : ℕ) :
    cr 7 m n = H 7 m n ∧ Upper.rectilinear 7 m n = H 7 m n := by
  by_cases low : min 7 (min m n) ≤ 6
  · exact exact_through_six low
  apply exactOfBound drawings (by decide) (by omega) (by omega)
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact concrete_model.c (by decide) x y (by omega) (seven_condition (by constructor <;> omega) x)
  · exact t concrete_model (ruleA (by decide) y x (seven_condition y x))
  · exact ruleA (by decide) x y (seven_condition x y)
  · exact ruleB (by decide) x y (seven_condition y (by omega)) (seven_condition x (by omega))

theorem exact_through_seven {l m n : ℕ} (h : min l (min m n) ≤ 7) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases low : min l (min m n) ≤ 6
  · exact exact_through_six low
  suffices b : cr l m n = H l m n from
    ⟨b, le_antisymm (Upper.rectilinear_le _ _ _) (b.ge.trans (cr_le_rectilinear _ _ _))⟩
  rcases (show l = 7 ∨ m = 7 ∨ n = 7 by omega) with rfl|rfl|rfl
  · exact (k7mn _ _).1
  · rw [cr_swap,H_comm_12]; exact (k7mn _ _).1
  · rw [cr_rev,H_comm_13]; exact (k7mn _ _).1

#print axioms seven_condition
#print axioms k7mn
#print axioms exact_through_seven
end Harborth.TripArc
