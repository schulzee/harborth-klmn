import TripOneGrid

/-! Swapping the column labels in a pair of cells preserves balance.
It sends the extra contacts at the identified vertex into the phantom
row-column intersection. -/
namespace Harborth.TripArc.One
open Harborth.Two Harborth.Ribbon
open Harborth.Two.GridModel (F)
open scoped Classical
noncomputable section
variable {m n : ℕ}

def turn {R : Type} (A : Cell m n → Cell m n → R) (e d : Cell m n) :=
  A (e.1,d.2) (d.1,e.2)

theorem turn_sum {R : Type} [AddCommMonoid R] (A : Cell m n → Cell m n → R) :
    (∑ e, ∑ d, turn A e d) = ∑ e, ∑ d, A e d := by
  let t : Cell m n × Cell m n ≃ Cell m n × Cell m n :=
    { toFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      invFun := fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Equiv.sum_comp t (fun p => A p.1 p.2)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  exact h

theorem turn_balanced {L : Labels F m n} {A : Matrix2 F m n} (h : Balanced L A) :
    Balanced L (turn A) :=
  ⟨fun i f => h.2.2.1 f.1 (i,f.2), fun j f => h.2.1 f.2 (f.1,j),
   fun i e => h.1 e.1 (i,e.2), fun j e => h.2.2.2 e.2 (e.1,j)⟩

private theorem balanced_cycle (z : Cell m n → F)
    (a : ∀ i, ∑ j, z (i,j) = 0) (b : ∀ j, ∑ i, z (i,j) = 0) :
    cycle (V := Row m ⊕ Row n) (fun e => .inl e.1) (fun e => .inr e.2) z := by
  intro v
  cases v <;> simp [Fintype.sum_prod_type, b]
  rw [Finset.sum_comm]
  simp [a]

variable (P : Stars 1 (m+1) (n+1))

def matrix (e d : Cell m n) := interaction F (path P e) (path P d)

theorem contract {L : Labels F m n} {A : Matrix2 F m n} (h : Balanced L A) :
    (∑ e, ∑ d, A e d * turn (matrix P) e d) = 0 := by
  have bal := turn_balanced h
  rw [← turn_sum]
  exact Ribbon.contraction (src := fun e : Cell m n => Sum.inl e.1)
      (dst := fun e => Sum.inr e.2) (Sum.elim (P.pos ∘ left) (P.pos ∘ right)) (path P)
      (walks P) (turn A)
      (fun e => balanced_cycle _ (fun i => bal.2.2.1 i e) (fun j => bal.2.2.2 j e))
      (fun e => balanced_cycle _ (fun i => bal.1 i e) (fun j => bal.2.1 j e))

theorem regular {e d : Cell m n} (h : Bip.Free e d) (x : e ≠ (0,0)) (y : d ≠ (0,0)) :
    turn (matrix P) e d = if turn (score P) e d = 1 then 1 else 0 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := d
  change i ≠ k ∧ j ≠ l at h
  change matrix P (i,l) (k,j) = if score P (i,l) (k,j) = 1 then 1 else 0
  have sep : ∀ s ∈ path P (i,l), ∀ t ∈ path P (k,j), Segment.Separate s t := by
    unfold path
    split
    · simp
    · rename_i a
      split
      · simp
      · rename_i b
        exact P.regular _ _ _ _ (diff a) (diff b) (left_inj.ne h.1) (apart x)
          (apart y).symm (right_inj.ne h.2.symm)
  rw [matrix,interaction_eq F sep,GridModel.odd_cast,score]
  simp only [h.1,h.2.symm,x,y,ne_eq,not_false_eq_true,and_self,if_true]

theorem row_order (i : Row m) : ∃ σ : Equiv.Perm (Row n), i ≠ 0 →
    ∀ j k, j ≠ k → turn (matrix P) (i,j) (i,k) =
        if σ.symm j < σ.symm k then 1 else 0 := by
  by_cases h : i = 0
  · exact ⟨1,fun z => (z h).elim⟩
  have live (j : Row n) : (i,j) ≠ (0,0) := fun eq => h (congrArg Prod.fst eq)
  let key (j : Row n) := OrderDual.toDual (P.order (left i) (right j))
  have inj : Function.Injective key := by
    intro j k eq
    by_contra bad
    exact P.distinct _ _ _ (diff (live j)) (diff (live k)) (right_inj.ne bad) eq
  obtain ⟨σ,hs⟩ := GridModel.sortKey key inj
  refine ⟨σ,fun _ j k jk => ?_⟩
  have o : σ.symm j < σ.symm k ↔ P.order (left i) (right k) < P.order (left i) (right j) :=
    hs _ _
  change interaction F (path P (i,k)) (path P (i,j)) = _
  rw [path,if_neg (live k),path,if_neg (live j)]
  simpa [o] using (P.spokes _ _ _ (diff (live k)) (diff (live j)) (right_inj.ne jk.symm)).value F

#print axioms contract
#print axioms regular
#print axioms row_order
end
end Harborth.TripArc.One
