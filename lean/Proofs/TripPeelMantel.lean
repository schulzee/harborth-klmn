import Mathlib.Tactic

/-! The graph of pairs unmarked in either direction is triangle-free.
A vertex of maximum weighted degree gives the weighted Mantel bound. -/
namespace Harborth.TripArc.Peel
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

private def blank (g : ι → ι → ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ g i j + g j i = 0

private def nbr (w : ι → ℝ) (g : ι → ι → ℕ) (i j : ι) : ℝ :=
  if blank g i j then w j else 0

private theorem blank_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (g : ι → ι → ℕ)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      1 ≤ g i j + g j i + g i k + g k i + g j k + g k j) :
    2*(∑ i, w i * ∑ j, nbr w g i j) ≤ (∑ i, w i)^2 := by
  cases isEmpty_or_nonempty ι with
  | inl => simp
  | inr hl =>
    let deg (i) := ∑ j, nbr w g i j
    let W := ∑ i, w i
    obtain ⟨x,_,top⟩ := univ.exists_max_image deg univ_nonempty
    have separate (i) (h : blank g x i) : deg x + deg i ≤ W := by
      unfold deg W
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have disj (p : blank g x j) (q : blank g i j) : False := by
        have := tri x i j h.1 p.1 q.1
        unfold blank at *
        omega
      unfold nbr
      split_ifs with p q
      · exact (disj p q).elim
      · simp
      · simp
      · simp [hw j]
    have point (i) : w i * deg i ≤ w i * deg x + nbr w g x i * (W - 2*deg x) := by
      unfold nbr
      split
      · rename_i h
        linarith only [mul_le_mul_of_nonneg_left (separate i h) (hw i)]
      · simpa using mul_le_mul_of_nonneg_left (top i (mem_univ i)) (hw i)
    have total := sum_le_sum (s:=univ) (fun i _ => point i)
    rw [sum_add_distrib,← sum_mul,← sum_mul] at total
    change (∑ i, w i * deg i) ≤ W * deg x + deg x * (W - 2*deg x) at total
    change 2*(∑ i, w i * deg i) ≤ W^2
    linarith only [total,sq_nonneg (W-2*deg x)]

theorem weighted_mantel (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (g : ι → ι → ℕ)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      1 ≤ g i j + g j i + g i k + g k i + g j k + g k j) :
    (∑ i, w i)^2 - 2*(∑ i, w i^2) ≤ 4*(∑ i, ∑ j, w i*w j*(g i j:ℝ)) := by
  let mass (i j : ι) := w i*w j*(g i j:ℝ)
  have hpos (i j) : 0 ≤ mass i j :=
    mul_nonneg (mul_nonneg (hw i) (hw j)) (by positivity)
  have point (i j) :
      w i*w j ≤ w i*nbr w g i j + (if j = i then w i^2 else 0) + mass i j + mass j i := by
    by_cases e : j = i
    · subst j
      simp only [nbr,blank,ne_eq,not_true_eq_false,false_and,if_false,mul_zero,if_true]
      linarith only [hpos i i]
    rw [if_neg e,nbr]
    split
    · linarith only [hpos i j,hpos j i]
    · rename_i h
      have big : (1:ℝ) ≤ (g i j:ℝ) + (g j i:ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero (show g i j + g j i ≠ 0 from fun z => h ⟨Ne.symm e,z⟩))
      unfold mass
      linarith only [mul_le_mul_of_nonneg_left big (mul_nonneg (hw i) (hw j))]
  have total := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => point i j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,← sum_mul] at total
  rw [sum_comm (f := fun i j => mass j i)] at total
  unfold mass at total
  linarith only [total,blank_bound w hw g tri]

#print axioms weighted_mantel
end
end Harborth.TripArc.Peel
