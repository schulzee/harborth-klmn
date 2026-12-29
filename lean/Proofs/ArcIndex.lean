import ArcMesh

namespace Harborth.Arc
open Harborth.Two Harborth.Two.GridModel
variable {m n N : ℕ}

theorem node_inj {e : E m n} (he : realEdge e) : Function.Injective (nodes (N := N) e) := by
  have ne : src e ≠ dst e := fun h => edge_color he (congrArg Upper.color h)
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head,ne]
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head,ne.symm]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head]

theorem free_ne {e d : E m n} (h : free e d) (i j : Fin (N+2)) :
    nodes e i ≠ nodes d j := by
  have ne : e ≠ d := fun eq => h.1 (congrArg Prod.fst eq)
  obtain ⟨a,b,c,t⟩ := free_endpoints h
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun eq => a (Sum.inl.inj eq)
    | succ j => cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head,b]
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head,c]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,t,ne]

theorem sibling_edges {e d : E m n} (h : siblings e d) :
    realEdge e ∧ realEdge d ∧ e ≠ d ∧ dst e ≠ src d ∧ dst e ≠ dst d := by
  obtain ⟨i,j,k,hjk,rfl,rfl⟩ := h
  have clean (x : Row n) : realEdge (ordinary i,x) := by
    exact ordinary_live i x
  exact ⟨clean j, clean k, fun eq => hjk (congrArg Prod.snd eq),
    fun eq => edge_color (clean j) (congrArg Upper.color eq.symm),target_inj.ne hjk⟩

theorem sibling_ne {e d : E m n} (h : siblings e d) (i j : Fin (N+2)) (hi : i ≠ 0) :
    nodes e i ≠ nodes d j := by
  obtain ⟨_,_,ne,a,b⟩ := sibling_edges h
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,head,a]
    | succ j =>
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [-Fin.succ_last,nodes,idx,b,ne]

#print axioms node_inj
#print axioms free_ne
#print axioms sibling_ne
end Harborth.Arc
