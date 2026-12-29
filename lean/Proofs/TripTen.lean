import TripPublic
import TenMain
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Witness grid evenData gridBits_orthogonal gridBits_adjacency)

theorem no_ten {h} : ¬ Witness 4 5 h 2 := by
  intro w
  obtain ⟨D,i,j,ne⟩ := extraction (by decide) (by decide) w
  let G := grid 4 5 h
  exact ne (EvenStage.Ten.grid_zero
    (evenData D G.s G.t G.hs G.ht) rfl rfl
    (gridBits_orthogonal D) (gridBits_adjacency D) (EvenStage.path_root i j))

theorem nine_ten : RowNine 10 :=
  row_nine (d:=5) (by decide) no_ten (BasePaper.Spoke.nine_no_cubic (by decide))

theorem v110 : Catalog ConditionI := catalog_of_ten nine_ten

theorem ten_odd {o} (ho : O o) :
    Both 9 9 o (H 9 9 o) ∧ Both 9 10 o (H 9 10 o) ∧
    Both 9 11 o (H 9 11 o) ∧ Both 10 10 o (H 10 10 o) := last_of_ten nine_ten ho

theorem ten_values :
    Both 9 9 10 3136 ∧ Both 9 10 10 3640 ∧ Both 10 10 10 4200 := numbers_of_ten nine_ten

#print axioms no_ten
#print axioms nine_ten
#print axioms v110
#print axioms ten_odd
#print axioms ten_values
end Harborth.TripArc
