import KTwoGrid

namespace Harborth.Two.GridModel
open Harborth.Upper Harborth.Two.Support
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {m n : ℕ}

/-- The rows and columns have opposite orientations on the two
    blocks incident to the special vertices, relative to Upper.ends. -/
def gridEdge : Edge 2 m n → Cell m n
  | .inl (i,j) => (ordinary j, special i)
  | .inr (.inl (j,k)) => (ordinary j, ordinary k)
  | .inr (.inr (k,i)) => (special i, ordinary k)

private lemma row_sum (g : Row m → ℕ) :
    (∑ i, g i) = (∑ i : Fin 2, g (special i)) + ∑ j : Fin m, g (ordinary j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, add_assoc (g _) (g _) (∑ j, g (ordinary j))]
  rfl

@[simp] theorem special_zero : special (m := m) 0 = 0 := rfl
@[simp] theorem special_one : special (m := m) 1 = 1 := rfl
@[simp] theorem ordinary_not_zero (j : Fin m) : ordinary j ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem ordinary_not_one (j : Fin m) : ordinary j ≠ 1 := by
  change j.succ.succ ≠ (0 : Fin (m+1)).succ
  exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)

lemma sum_live (x : Row m → K) (w : Row n → K) (hx : Function.Injective x)
    (hw : Function.Injective w) (g : Cell m n → ℕ) :
    (∑ e, if Phantom (labels x w hx hw) e then 0 else g e) =
    ∑ h : Edge 2 m n, g (gridEdge h) := by
  have S (i : Fin 2) : special (m := m) i = 0 ∨ special (m := m) i = 1 := by
    fin_cases i <;> simp
  have T' (i : Fin 2) : special (m := n) i = 0 ∨ special (m := n) i = 1 := by
    fin_cases i <;> simp
  rw [Fintype.sum_prod_type, row_sum]
  simp only [row_sum (m := n), Phantom, labels, S, T', and_self, if_true,
    ordinary_not_zero, ordinary_not_one, or_self, and_false, false_and, if_false,
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, Fintype.sum_sum_type,
    Fintype.sum_prod_type, gridEdge]
  rw [Finset.sum_comm (γ := Fin 2), Finset.sum_comm (γ := Fin m)]
  omega

theorem source_target_first (m n : ℕ) :
    source (m := m) (n := n) 0 = target 0 := rfl

theorem source_target_second (m n : ℕ) :
    source (m := m) (n := n) 1 = target 1 := rfl

private lemma cross_mixed (f : Place 2 m n) (x : Row m → K) (w : Row n → K)
    (hx : Function.Injective x) (hw : Function.Injective w) {e d : Cell m n}
    (h : Mixed (labels x w hx hw) e d) :
    bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) = 0 := by
  have h₁ (a b : Cell m n) (h : src a = dst b) :
      bit (f (src a)) (f (dst a)) (f (src b)) (f (dst b)) = 0 := by
    rw [bit_rev, ← h, share_first]
  have h₂ (a b : Cell m n) (h : src b = dst a) :
      bit (f (src a)) (f (dst a)) (f (src b)) (f (dst b)) = 0 := by
    rw [bit_swap]; exact h₁ b a h
  simp only [Mixed, labels] at h
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · apply h₁; rw [src, dst, h, k]; rfl
  · apply h₂; rw [src, dst, h, k]; rfl
  · apply h₁; rw [src, dst, h, k]; rfl
  · apply h₂; rw [src, dst, h, k]; rfl

private lemma clip (f : Place 2 m n) (x : Row m → K) (w : Row n → K)
    (hx : Function.Injective x) (hw : Function.Injective w) (e d : Cell m n) :
    (if Free (labels x w hx hw) e d then
        bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) else 0) =
    if Phantom (labels x w hx hw) e then 0 else
    if Phantom (labels x w hx hw) d then 0 else
      bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) := by
  by_cases ehr : e.1 = d.1
  · have a : src e = src d := congrArg source ehr
    simp [Free, ehr, a, share_first]
  by_cases ehc : e.2 = d.2
  · have a : dst e = dst d := congrArg target ehc
    simp [Free, ehc, a, share_last]
  by_cases hm : Mixed (labels x w hx hw) e d
  · simp [cross_mixed f x w hx hw hm]
  unfold Free
  split_ifs <;> tauto

theorem oriented (e : Edge 2 m n) :
    (src (gridEdge e) = (ends e).1 ∧ dst (gridEdge e) = (ends e).2) ∨
    (src (gridEdge e) = (ends e).2 ∧ dst (gridEdge e) = (ends e).1) := by
  rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩) <;> simp [src, dst, gridEdge, ends]

lemma grid_bit (f : Place 2 m n) (e d : Edge 2 m n) :
    bit (f (src (gridEdge e))) (f (dst (gridEdge e)))
      (f (src (gridEdge d))) (f (dst (gridEdge d))) =
    bit (segment f e).1 (segment f e).2 (segment f d).1 (segment f d).2 := by
  have rev (p q r s : Point) : bit p q r s = bit q p r s := by
    rw [bit_swap, bit_rev, bit_swap]
  rcases oriented e with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases oriented d with ⟨c,h⟩ | ⟨c,h⟩ <;>
    rw [a,b,c,h] <;> simp only [Harborth.Upper.segment]
  · rw [bit_rev]
  · rw [rev]
  · rw [bit_rev,rev]

theorem ordered_count (x : Row m → K) (w : Row n → K) (hx : Function.Injective x)
    (hw : Function.Injective w) (f : Place 2 m n) :
    (∑ e, ∑ d, if Free (labels x w hx hw) e d then
      bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) else 0) =
      2 * count f := by
  simp only [clip f x w hx hw]
  have squash (e : Cell m n) :
      (∑ d, if Phantom (labels x w hx hw) e then 0 else
         if Phantom (labels x w hx hw) d then 0 else
           bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d))) =
      if Phantom (labels x w hx hw) e then 0 else
        ∑ d, if Phantom (labels x w hx hw) d then 0 else
           bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) := by
    by_cases h : Phantom (labels x w hx hw) e <;> simp [h]
  simp only [squash]
  rw [sum_live, ← Harborth.Upper.ordered_count]
  unfold pairs
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_live]
  exact Finset.sum_congr rfl fun d _ => grid_bit f e d

#print axioms ordered_count
end
end Harborth.Two.GridModel
