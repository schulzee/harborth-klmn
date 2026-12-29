import OrderFreeAxis

/-! Count the ordered keys and the within-class pairs on each axis. -/
namespace Harborth.OrderFree
open Finset
variable {n : ℕ}

private lemma strict (s : Finset (Fin n)) :
    2 * ((s ×ˢ s).filter (fun t => t.1 < t.2)).card + s.card = s.card * s.card := by
  rw [card_filter,sum_product,two_mul]
  nth_rw 2 [sum_comm]
  have d : s.card = ∑ i ∈ s, ∑ j ∈ s, if i=j then 1 else 0 := by
    symm
    calc
      _ = ∑ _ ∈ s, 1 := sum_congr rfl fun i h => by simp [h]
      _ = _ := by simp
  conv_lhs => arg 2; rw [d]
  simp only [← sum_add_distrib]
  have c : s.card * s.card = ∑ _ ∈ s, ∑ _ ∈ s, (1:ℕ) := by simp
  rw [c]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,h.not_gt]
  · simp
  · simp [h,h.ne',h.not_gt]

theorem triangle_card (d : ℕ) :
    ((univ : Finset (Fin d × Fin d)).filter fun t => t.1 ≤ t.2).card = (d+1).choose 2 := by
  have h := strict (univ : Finset (Fin d))
  have p := card_filter_add_card_filter_not (s := (univ : Finset (Fin d × Fin d)))
    (fun t => t.1 ≤ t.2)
  have rev : ((univ : Finset (Fin d × Fin d)).filter fun t => t.2 < t.1).card =
      ((univ : Finset (Fin d × Fin d)).filter fun t => t.1 < t.2).card := by
    refine card_bij' (fun t _ => t.swap) (fun t _ => t.swap) ?_ ?_ (by intros; rfl) (by intros; rfl)
    all_goals intro t ht; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  simp only [univ_product_univ,card_univ,Fintype.card_fin,Fintype.card_prod,not_le,rev] at h p
  rw [Nat.choose_two_right,Nat.add_sub_cancel,add_mul,one_mul]
  omega

private lemma near_card (A : Axis n) :
    2*((univ : Finset (Fin n × Fin n)).filter (fun t => A.near t.1 t.2)).card +
      A.side.card + A.sideᶜ.card = A.side.card*A.side.card + A.sideᶜ.card*A.sideᶜ.card := by
  have eq : ((univ : Finset (Fin n × Fin n)).filter (fun t => A.near t.1 t.2)) =
      ((A.side ×ˢ A.side).filter fun t => t.1 < t.2) ∪
      ((A.sideᶜ ×ˢ A.sideᶜ).filter fun t => t.1 < t.2) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_product,mem_compl]
    unfold Axis.near Axis.same
    tauto
  rw [eq,card_union_of_disjoint]
  · have a := strict A.side
    have b := strict A.sideᶜ
    omega
  · apply disjoint_left.mpr
    intro t h k
    simp only [mem_filter,mem_product,mem_compl] at h k
    exact k.1.1 h.1.1

theorem near_even (A : Axis (2*n)) (h : A.side.card = n) :
    ((univ : Finset (Fin (2*n) × Fin (2*n))).filter (fun t => A.near t.1 t.2)).card = n*(n-1) := by
  have p := near_card A
  have c : A.sideᶜ.card = n := by rw [card_compl,h,Fintype.card_fin]; omega
  rw [h,c] at p
  rw [Nat.mul_sub,mul_one]
  omega

theorem near_odd (P : Axis (2*n+1)) (h : P.side.card = n+1) :
    ((univ : Finset (Fin (2*n+1) × Fin (2*n+1))).filter (fun t => P.near t.1 t.2)).card = n^2 := by
  have p := near_card P
  have c : P.sideᶜ.card = n := by rw [card_compl,h,Fintype.card_fin]; omega
  rw [h,c] at p
  nlinarith

#print axioms triangle_card
#print axioms near_even
#print axioms near_odd
end Harborth.OrderFree
