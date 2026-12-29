import TwoEven47Restrict
import Even47Variance

namespace Harborth.TwoEven47
open Finset Harborth.BasePaper Harborth.BasePaper.Pencil Harborth.Upper Harborth.Ribbon
open Even47 (A T F BipTable)
noncomputable section
variable {l m n k a d : ℕ}
variable (ix : A k ≃ Fin l ⊕ Fin m)

def edge (p : A k × Fin n) : Edge l m n := starC p.2 (ix p.1)

theorem edge_closed (x : A k × Fin n → F) (r : ∀ p, ∑ i, x (p,i) = 0)
    (c : ∀ i, ∑ p, x (p,i) = 0) : Closed (edge ix) x := by
  intro f
  let g : A k → F := fun p => f (Sum.elim Sum.inl (fun j => .inr (.inl j)) (ix p))
  let h : Fin n → F := fun i => f (.inr (.inr i))
  have ends_eq (p : A k) (i : Fin n) :
      f (PL.first (edge ix (p,i))) + f (PL.lastV (edge ix (p,i))) = g p + h i := by
    unfold g h edge
    cases ix p <;> simp [PL.first,PL.lastV,ends,starC,add_comm]
  rw [Fintype.sum_prod_type]
  simp only [ends_eq,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun p i => x (p,i) * h i)]
  simp [← sum_mul,r,c]

theorem edge_sep (p q : A k) (i j : Fin n) :
    Separate (edge ix (p,i)) (edge ix (q,j)) ↔ p ≠ q ∧ i ≠ j := by
  rw [← ix.injective.ne_iff]
  unfold edge
  cases ix p <;> cases ix q <;> simp [Separate,starC,ends,and_comm]

theorem edge_inj : Function.Injective (edge (n:=n) ix) := by
  rintro ⟨p,i⟩ ⟨q,j⟩
  rw [Prod.mk.injEq,← ix.injective.eq_iff]
  unfold edge
  cases ix p <;> cases ix q <;> simp [starC,and_comm]

def merged (B : Strip.B1 F l m n) : BipTable k (Fin n) where
  R e f := B.bit (edge ix e) (edge ix f)
  incident i p q hne := by
    apply B.adj
    · exact (edge_inj ix).ne (by simp [hne])
    · simp [edge_sep]
  separate i j p q hi hp := B.disjoint _ _ ((edge_sep ..).mpr ⟨hp,hi⟩)
  cycles u v ur uc vr vc := products _ B (edge_closed ix u ur uc) (edge_closed ix v vr vc)

def index (a d : ℕ) : A (a+d) ≃ Even47.T a d :=
  (Fintype.equivFinOfCardEq (by simp [A,Even47.T]; omega)).symm

#print axioms merged
end
end Harborth.TwoEven47
