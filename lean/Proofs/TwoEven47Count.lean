import TwoEven47Merged

namespace Harborth.TwoEven47
open Finset Harborth.BasePaper.Pencil Harborth.Upper
open Even47 (A F BipTable)
noncomputable section
open scoped Classical
variable {l m n k : ℕ} (B : Strip.B1 F l m n)

def hit (e f : Edge l m n) : ℤ := if Separate e f ∧ B.bit e f = 1 then 1 else 0

theorem hit_swap (e f : Edge l m n) : hit B e f = hit B f e := by
  have equiv : Separate e f ↔ Separate f e := by
    simp only [Separate,ne_comm]; tauto
  by_cases h : Separate e f
  · simp only [hit,B.disjoint _ _ h,equiv]
  simp [hit,h,mt equiv.mpr h]

variable (ix : A k ≃ Fin l ⊕ Fin m)
abbrev Grid (l m : ℕ) := Fin l × Fin m
abbrev TC (k n : ℕ) := A k × Fin n

def mix : ℤ :=
  ∑ p : Grid l m, ∑ q : TC k n, hit B (.inl p) (edge ix q)

theorem sum_edges (f : Edge l m n → ℤ) :
    ∑ e, f e = ∑ p : Grid l m, f (.inl p) + ∑ q : TC k n, f (edge ix q) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,edge]
  rw [Equiv.sum_comp ix (fun t => ∑ j, f (starC j t))]
  simp only [Fintype.sum_sum_type,starC,Sum.elim_inl,Sum.elim_inr]
  rw [sum_comm (f:=fun i j => f (.inr (.inr (j,i)))),add_comm (∑ x : Fin n, _)]

theorem split_hits :
    ∑ e, ∑ f, hit B e f =
      (∑ p : Grid l m, ∑ q : Grid l m, hit B (.inl p) (.inl q)) +
      (∑ p : TC k n, ∑ q : TC k n, hit B (edge ix p) (edge ix q)) + 2*mix B ix := by
  rw [sum_edges ix]
  simp_rw [sum_edges ix (fun f => hit B _ f),sum_add_distrib]
  have h : ∑ q : TC k n, ∑ p : Grid l m, hit B (edge ix q) (.inl p) = mix B ix := by
    rw [sum_comm]
    simp_rw [hit_swap B (edge ix _) (.inl _)]
    rfl
  rw [h]
  unfold mix
  ring

theorem half_hits {ι : Type} [Fintype ι] (e : ι → Edge l m n) (v : ι → ℕ)
    (hv : ∀ i j, Separate (e i) (e j) → v i ≠ v j) :
    ∑ i, ∑ j, hit B (e i) (e j) =
      2*(∑ i, ∑ j, if v i < v j then hit B (e i) (e j) else 0) := by
  let g (i j : ι) := if v i < v j then hit B (e i) (e j) else 0
  have split (p q : ι) : hit B (e p) (e q) = g p q + g q p := by
    rcases lt_trichotomy (v p) (v q) with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · simp [g,hit,h,mt (hv p q) (not_not.mpr h)]
    · simp [g,h,not_lt.mpr h.le,hit_swap B (e q)]
  conv_lhs => simp only [split,sum_add_distrib]
  rw [sum_comm (f:=fun p q => g q p),← two_mul]

#print axioms split_hits
#print axioms half_hits
end
end Harborth.TwoEven47
