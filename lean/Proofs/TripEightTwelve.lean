import TripEight
import CubicMain
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil

theorem eleven_eight {o : ℕ} (ho : O o) : ConditionI 11 8 o :=
  eight_condition (a:=5) (by decide) (eight_input (by decide))
    (fun _ {h} => BasePaper.Spoke.Cubic.exclusion h) ho

theorem k8_to_twelve {m : ℕ} (hm : 8 ≤ m) (up : m ≤ 12) (n : ℕ) :
    cr 8 m n = H 8 m n ∧ Upper.rectilinear 8 m n = H 8 m n := by
  by_cases h : m ≤ 10
  · exact k8_to_ten hm h n
  exact k8_neighbor (by decide : O 11) eleven_eight (by omega) up n

#print axioms eleven_eight
#print axioms k8_to_twelve
end Harborth.TripArc
