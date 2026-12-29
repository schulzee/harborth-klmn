import TwoEven47Count
import ThreeOdd47Drawing

namespace Harborth.TwoEven47
open Finset Harborth.BasePaper.Pencil Harborth.Upper
open Even47 (A F BipTable gridCount)
noncomputable section
open scoped Classical
variable {l m n k a d : ℕ} (B : Strip.B1 F l m n)
variable (ix : A k ≃ Fin l ⊕ Fin m)

theorem tc_count :
    ∑ p : TC k n, ∑ q : TC k n, hit B (edge ix p) (edge ix q) = 2*(merged ix B).count := by
  have sep : ∀ p q : TC k n, Separate (edge ix p) (edge ix q) → p.1.val ≠ q.1.val := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    exact fun e => ((edge_sep ..).mp h).1 (Fin.ext e)
  rw [half_hits B _ (fun p => p.1.val) sep]
  congr 1
  let g (p q : TC k n) := if p.1.val < q.1.val then hit B (edge ix p) (edge ix q) else 0
  change ∑ p, ∑ q, g p q = _
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  unfold BipTable.count
  refine sum_congr rfl fun i _ => ?_
  have commute (p : A k) : (∑ q, ∑ j, g (p,i) (q,j)) = ∑ j, ∑ q, g (p,i) (q,j) := sum_comm
  simp_rw [commute]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [g,hit,h,edge_sep]
  simp only [h,if_false,BipTable.oneWay,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : p < q
  · simp [g,hit,edge_sep,e,e.ne,h,merged]
  simp [g,e]

variable (C : Table a d n) (b : Fin n)

theorem ab_count :
    ∑ p : Grid (2*a) (2*d), ∑ q : Grid (2*a) (2*d), hit C (.inl p) (.inl q) =
    2*(gridCount (grid b C):ℤ) := by
  have sep : ∀ p q : Grid (2*a) (2*d),
      Separate (n:=n) (.inl p) (.inl q) → p.1.val ≠ q.1.val := by
    intro p q h e
    exact h.1 (congrArg Sum.inl (Fin.ext e))
  rw [half_hits C _ (fun p => p.1.val) sep]
  congr 1
  unfold gridCount
  conv_rhs => rw [card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p.1 < q.1
  · simp [hit,Separate,ends,grid,embed,h,h.ne,show p.1.val < q.1.val from h]
  simp [h,show ¬p.1.val < q.1.val from h]

theorem full_count :
    (ThreeOdd47.fullCount C:ℤ) =
      gridCount (grid b C) + (merged (index a d) C).count + mix C (index a d) := by
  have h := split_hits C (index a d)
  rw [ab_count C b,tc_count] at h
  let s := ∑ e, ∑ f, if Separate e f ∧ C.bit e f = 1 then 1 else 0
  have e : (s:ℤ) = ∑ i, ∑ j, hit C i j := by
    simp only [s,hit,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  change ((s/2:ℕ):ℤ) = _
  omega

#print axioms full_count
end
end Harborth.TwoEven47
