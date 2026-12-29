import BaseReal

namespace Harborth.BasePaper
open Harborth.MainConjecture Harborth.Upper Harborth.Ribbon Harborth.Two
open Harborth.Two.GridModel Harborth.Two.Support
open scoped Classical
noncomputable section
namespace PL
variable {m n : ℕ} (P : PL 2 m n)

def cells (e : Cell m n) := P.pieces (src e) (dst e)

theorem rotation (i : Fin m) : ∃ σ : Equiv.Perm (Row n), ∀ j k, j ≠ k →
    Pair (P.cells (GridModel.ordinary i,j)) (P.cells (GridModel.ordinary i,k))
      (decide (σ.symm j < σ.symm k)) := by
  let o (j : Row n) := P.order (source (GridModel.ordinary i)) (target j)
  have ne (j : Row n) := GridModel.edge_color (ordinary_live i j)
  have inj : Function.Injective o := by
    intro j k eq
    by_contra h
    exact P.distinct _ _ _ (ne j) (ne k) (target_inj.ne h) eq
  obtain ⟨σ,hσ⟩ := sortKey o inj
  refine ⟨σ,fun j k h => ?_⟩
  rw [show decide (σ.symm j < σ.symm k) = decide (o j < o k) from
    decide_eq_decide.mpr (hσ j k)]
  exact P.spokes _ _ _ (ne j) (ne k) (target_inj.ne h)

def grid : Drawing m n where
  pos := P.pos
  injective := P.inj
  pieces := P.cells
  path := fun _ h => P.path _ _ (GridModel.edge_color h)
  regular := by
    intro e d h
    obtain ⟨a,b,c,f⟩ := free_endpoints h
    exact P.regular _ _ _ _ (GridModel.edge_color h.2.2.1) (GridModel.edge_color h.2.2.2.1)
      a b c f
  rotation := fun i => (P.rotation i).choose
  spokes := fun i => (P.rotation i).choose_spec

theorem oriented_cells (e : Edge 2 m n) : P.cells (gridEdge e) = P.pathOf e ∨
    P.cells (gridEdge e) = (P.pathOf e).reverse := by
  unfold cells pathOf
  rcases oriented e with ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl (by rw [x,y])
  · exact .inr (by rw [x,y,P.rev _ _ (Upper.edge_color e)])

theorem gridBound : P.grid.total / 2 ≤ P.cr := by
  apply Nat.div_le_div_right
  let a (e d : Cell m n) := number (P.cells e) (P.cells d)
  have one (e : Cell m n) :
      (∑ d, if Phantom (lab m n) d then 0 else a e d) = ∑ f : Edge 2 m n, a e (gridEdge f) :=
    sum_live nodes nodes node_inj node_inj (a e)
  calc
    P.grid.total ≤ ∑ e, if Phantom (lab m n) e then 0 else
        ∑ d, if Phantom (lab m n) d then 0 else a e d := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : Phantom (lab m n) e
      · rw [if_pos h]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro d _
        exact if_neg (fun p => p.2.2.1 h)
      rw [if_neg h]
      apply Finset.sum_le_sum
      intro d _
      by_cases b : Free (lab m n) e d
      · rw [if_pos b, if_neg b.2.2.2.1]
        exact le_rfl
      rw [if_neg b]
      exact Nat.zero_le _
    _ = ∑ e, ∑ d, P.wt e d := by
      simp_rw [one]
      unfold lab
      rw [sum_live nodes nodes node_inj node_inj (fun x => ∑ f : Edge 2 m n, a x (gridEdge f))]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
      unfold a wt
      rcases P.oriented_cells e with u|u <;> rcases P.oriented_cells d with v|v <;>
        simp only [u,v,reverseLeft,reverseRight]

theorem twoLower (a : 0 < m) (b : 0 < n) : H 2 m n ≤ P.cr :=
  (P.grid.lower a b).trans P.gridBound

end PL

theorem two : ∀ {m n}, 0 < m → 0 < n → Chain.B Good 2 m n := by
  rintro m n a b _ ⟨P,rfl⟩
  exact P.twoLower a b

theorem twoOrdinary (m n : ℕ) (a : 0 < m) (b : 0 < n) :
    ordinary 2 m n = Two.cr m n ∧ rectilinear 2 m n = H 2 m n := by
  rw [(Two.k2mn m n a b).1]
  exact Chain.exactOfBound drawings (by decide) a b (two a b)

theorem connected {I P : Chain.Triple Prop} (D : Geometry Good I) (F : Chain.OrderFacts I P)
    {l m n} (a : 0 < l) (b : 0 < m) (c : 0 < n) (size : Chain.Published l m n) :
    ordinary l m n = H l m n ∧ rectilinear l m n = H l m n :=
  larger D F drawings two a b c size

#print axioms two
#print axioms twoOrdinary
#print axioms connected
end
end Harborth.BasePaper
