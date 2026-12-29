import TripStarsMesh

namespace Harborth.TripArc.Dart
variable {l m n N : ℕ}

theorem node_inj (e : H l m n) : Function.Injective (nodes (N := N) e) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]

theorem free_ne {e d : H l m n} (h : src e ≠ src d ∧ edge e ≠ edge d) (i j : Fin (N+2)) :
    nodes e i ≠ nodes d j := by
  have ne : e ≠ d := fun eq => h.2 (congrArg edge eq)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun eq => h.1 (Sum.inl.inj (Sum.inl.inj eq))
    | succ j => cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,h.2,ne]

theorem sibling_ne {e d : H l m n} (h : siblings e d) (i j : Fin (N+2)) (hi : i ≠ 0) :
    nodes e i ≠ nodes d j := by
  have ne : e ≠ d := fun eq => h.2 (congrArg edge eq)
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,h.2,ne]

#print axioms node_inj
#print axioms free_ne
#print axioms sibling_ne
end Harborth.TripArc.Dart
