import TripGridEight
import EightMain

namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (grid evenData gridBits_orthogonal gridBits_adjacency)

theorem eight_input {a : ℕ} (ha : a = 4 ∨ a = 5) : EightInput a := by
  intro h w
  obtain ⟨D,i,j,ne⟩ := extraction (by omega) (by decide) w
  let G := grid a 4 h
  exact ne (EvenStage.Eight.grid_zero (by omega) (by omega)
    (evenData D G.s G.t G.hs G.ht) rfl rfl (gridBits_orthogonal D)
    (gridBits_adjacency D) (EvenStage.path_root i j))

theorem nine_eight {o : ℕ} (ho : O o) : ConditionI 9 8 o :=
  eight_condition (a:=4) (by decide) (eight_input (by decide)) (by simp) ho

theorem k8_neighbor {k : ℕ} (hk : O k) (test : ∀ {o}, O o → ConditionI k 8 o)
    {m : ℕ} (hm : k ≤ m) (up : m ≤ k+1) (n : ℕ) :
    cr 8 m n = H 8 m n ∧ Upper.rectilinear 8 m n = H 8 m n := by
  by_cases low : min 8 (min m n) ≤ 7
  · exact exact_through_seven low
  apply exactOfBound drawings (by decide) (by omega) (by omega)
  obtain ⟨left,right⟩ := eight_neighbor hk test n
  rcases (show m = k ∨ m = k+1 by omega) with rfl|rfl
  · exact left
  · exact right

theorem k8_to_ten {m : ℕ} (hm : 8 ≤ m) (up : m ≤ 10) (n : ℕ) :
    cr 8 m n = H 8 m n ∧ Upper.rectilinear 8 m n = H 8 m n := by
  by_cases h : m = 8
  · subst m; exact k88n n
  exact k8_neighbor (by decide : O 9) nine_eight (by omega) up n

theorem k99_odd {o : ℕ} (ho : O o) :
    cr 9 9 o = H 9 9 o ∧ Upper.rectilinear 9 9 o = H 9 9 o :=
  exactOfBound drawings (by decide) (by decide) (by omega)
    (t concrete_model (concrete_model.c (by decide) ho (by decide) (by decide) (nine_eight ho)))

theorem k999 : cr 9 9 9 = 2688 ∧ Upper.rectilinear 9 9 9 = 2688 :=
  k99_odd (by decide : O 9)

#print axioms eight_input
#print axioms nine_eight
#print axioms k8_to_ten
#print axioms k99_odd
#print axioms k999
end Harborth.TripArc
