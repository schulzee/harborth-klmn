import OrderFreeCount

/-! Exact count for the sum-cap-only support, and the three numerical
dimension bounds of Corollary 9 (Hub #200). -/

namespace Harborth.OrderFree
open Finset
variable {n : ℕ}

private lemma swap_mem {t : Slot × Slot} (h : t ∈ ordered n) : t.swap ∈ ordered n := by
  simp only [ordered, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at *
  exact ⟨⟨h.1.2,h.1.1⟩,by have := h.2; unfold caps at *; omega⟩

private lemma orient :
    (ordered n).card = 2 * (support n).card +
      ((ordered n).filter (fun t => t.1 = t.2)).card := by
  have rev : ((ordered n).filter (fun t => toLex t.2 < toLex t.1)).card =
      (support n).card := by
    refine card_bij' (fun t _ => t.swap) (fun t _ => t.swap) ?_ ?_ (by intros; rfl) (by intros; rfl)
    · intro t ht
      exact mem_filter.mpr ⟨swap_mem (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    · intro t ht
      exact mem_filter.mpr ⟨swap_mem (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  rw [two_mul]
  nth_rw 1 [← rev]
  simp only [support, card_filter, ← sum_add_distrib]
  exact Eq.trans (by simp : (ordered n).card = ∑ _ ∈ ordered n, 1) (by
    refine sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy (toLex t.1) (toLex t.2) with h|h|h
    · simp [h,h.not_gt, show t.1 ≠ t.2 from fun e => h.ne (congrArg toLex e)]
    · have e : t.1 = t.2 := congrArg ofLex h
      simp [e]
    · simp [h,h.not_gt, show t.1 ≠ t.2 from fun e => h.ne (congrArg toLex e.symm)])

private lemma diag_count (hn : 2 ≤ n) :
    ((ordered n).filter (fun t => t.1 = t.2)).card = n*n - 1 := by
  let D := (range n ×ˢ range n).erase (n-1,n-1)
  have sz : D.card = n*n-1 := by
    unfold D
    rw [card_erase_of_mem,card_product,card_range]
    simp; omega
  rw [← sz]
  refine card_bij' (fun t _ => t.1) (fun x _ => (x,x)) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    simp only [D,ordered,slots,mem_erase,mem_filter,mem_product,mem_range,ne_eq,Prod.mk.injEq] at *
    simp only [caps] at *
    omega
  · rintro ⟨a,b⟩ h
    simp only [D,ordered,slots,mem_erase,mem_filter,mem_product,mem_range,ne_eq,Prod.mk.injEq] at *
    simp only [caps] at *
    refine ⟨?_,trivial⟩
    omega
  · rintro ⟨x,y⟩ h
    change (x,x) = (x,y)
    exact congrArg (fun t => (x,t)) (mem_filter.mp h).2

private def rect (M f : ℕ) := (M+1-f)*(M-f)
private def square (M f : ℕ) := (M-f)^2

private lemma row_count {f e : ℕ} (hf : f < 2*n-2) (he : e < 2*n-2) :
    ((slots n).filter (caps n (f,e))).card =
      (if e < f then rect (2*n-2) f else 0) +
      (if f < e then rect (2*n-2) e else 0) +
      (if f = e then square (2*n-2) f else 0) := by
  let M := 2*n-2
  rcases lt_trichotomy f e with h|rfl|h
  · have eq : (slots n).filter (caps n (f,e)) = range (M-e) ×ˢ range (M+1-e) := by
      ext ⟨g,k⟩
      simp [slots,caps,M]; omega
    rw [eq,card_product,card_range,card_range]
    simp [h,h.not_gt,h.ne,rect,M,mul_comm]
  · have eq : (slots n).filter (caps n (f,f)) = range (M-f) ×ˢ range (M-f) := by
      ext ⟨g,k⟩
      simp [slots,caps,M]; omega
    rw [eq,card_product,card_range]
    simp [square,M,pow_two]
  · have eq : (slots n).filter (caps n (f,e)) = range (M+1-f) ×ˢ range (M-f) := by
      ext ⟨g,k⟩
      simp [slots,caps,M]; omega
    rw [eq,card_product,card_range,card_range]
    simp [h,h.not_gt,h.ne',rect,M]

private lemma sum_rect (M : ℕ) :
    (∑ f ∈ range M, ∑ e ∈ range M, if e < f then rect M f else 0)
      = ∑ f ∈ range M, f * rect M f := by
  refine sum_congr rfl fun f hf => ?_
  have h : (range M).filter (fun e => e < f) = range f := by
    ext e
    simp only [mem_range, mem_filter]
    have := mem_range.mp hf
    omega
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul]

private lemma ordered_count (n : ℕ) :
    (ordered n).card = ∑ f ∈ range (2*n-2), (2*(f*rect (2*n-2) f) + square (2*n-2) f) := by
  let M := 2*n-2
  have layer : (ordered n).card =
      ∑ f ∈ range M, ∑ e ∈ range M, ((slots n).filter (caps n (f,e))).card := by
    rw [ordered,card_filter,sum_product]
    conv_lhs => arg 1; unfold slots
    rw [sum_product]
    simp only [card_filter]
    rfl
  rw [layer]
  have rev : (∑ f ∈ range M, ∑ e ∈ range M, if f < e then rect M e else 0) =
      ∑ f ∈ range M, f*rect M f := by rw [sum_comm,sum_rect]
  have diag (f : ℕ) (h : f ∈ range M) :
      (∑ e ∈ range M, if f = e then square M f else 0) = square M f := by simp [h]
  calc
    _ = ∑ f ∈ range M, ∑ e ∈ range M,
        ((if e < f then rect M f else 0) + (if f < e then rect M e else 0)
        + (if f = e then square M f else 0)) := by
      refine sum_congr rfl fun f hf => sum_congr rfl fun e he => ?_
      exact row_count (mem_range.mp hf) (mem_range.mp he)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_rect,rev,sum_congr rfl diag,← two_mul,← Finset.mul_sum]

private lemma sum_eval (M k : ℕ) (h : k ≤ M) :
    6*((∑ f ∈ range k, (2*(f*rect M f) + square M f) : ℕ) : ℤ) =
      6*(k:ℤ)^2*M^2 - (4*M+1 : ℤ)*k*(k-1 : ℤ)*(2*k-1 : ℤ) +
        3*((k:ℤ)*(k-1:ℤ))^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_add,mul_add,ih (by omega)]
    unfold rect square
    push_cast [Nat.cast_sub (show k ≤ M + 1 by omega), Nat.cast_sub (show k ≤ M by omega)]
    ring

theorem support_card (hn : 2 ≤ n) :
    12*((support n).card : ℤ) = 16*(n:ℤ)^4 - 32*n^3 + 2*n^2 + 14*n := by
  have h := sum_eval (2*n-2) (2*n-2) le_rfl
  rw [← ordered_count,orient,diag_count hn] at h
  have nn : 1 ≤ n*n := Nat.mul_pos (by omega) (by omega)
  push_cast [Nat.cast_sub nn,Nat.cast_sub (show 2 ≤ 2*n by omega)] at h
  ring_nf at h ⊢
  linarith

#print axioms support_card

private lemma twice_choose (k : ℕ) : 2 * (k+1).choose 2 = (k+1)*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,mul_add,ih]
    ring

private lemma keys (n k : ℕ) :
    12 * (((n+1).choose 2 : ℤ) * ((k+1).choose 2 : ℤ)) =
      3 * ((n:ℤ)+1) * n * ((k:ℤ)+1) * k := by
  have h := congrArg (fun i : ℕ => (i : ℤ)) (twice_choose n)
  have g := congrArg (fun i : ℕ => (i : ℤ)) (twice_choose k)
  push_cast at h g
  linear_combination 3 * congrArg₂ (· * ·) h g

variable {dim : ℕ}

theorem odd_bound (hn : 2 ≤ n)
    (h : (support n).card ≤ dim + n^2*(n*(n-1)) + (n+1).choose 2 * (n+2).choose 2) :
    (n:ℤ)^4 - 32*n^3 - 13*n^2 + 8*n ≤ 12*(dim:ℤ) := by
  have s := support_card hn
  have k := keys n (n+1)
  have e := Int.ofNat_le.mpr h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at e k
  linear_combination 12*e - s + k

theorem even_bound (hn : 2 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + (n+1).choose 2 * (n+1).choose 2) :
    (n:ℤ)^4 - 14*n^3 - 13*n^2 + 14*n ≤ 12*(dim:ℤ) := by
  have s := support_card hn
  have k := keys n n
  have e := Int.ofNat_le.mpr h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at e
  linear_combination 12*e - s + k

theorem limit_bound (hn : 2 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + n*(n-1) + (n+1).choose 2 * (n+1).choose 2) :
    (n:ℤ)^4 - 14*n^3 - 25*n^2 + 26*n ≤ 12*(dim:ℤ) := by
  have s := support_card hn
  have k := keys n n
  have e := Int.ofNat_le.mpr h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at e
  linear_combination 12*e - s + k

#print axioms odd_bound
#print axioms even_bound
#print axioms limit_bound

theorem even_minimum (hn : 15 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + (n+1).choose 2 * (n+1).choose 2) : 55 ≤ dim := by
  have e := even_bound (by omega) h
  have t : 660 ≤ (n:ℤ)^4 - 14*n^3 - 13*n^2 + 14*n := by
    clear h e
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 15 := ⟨n-15,by omega⟩
    clear hn
    push_cast
    have g : 0 ≤ 3674*(k:ℤ) + 707*k^2 + 46*k^3 + k^4 := by positivity
    linear_combination g
  omega

theorem even_pos (hn : 15 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + (n+1).choose 2 * (n+1).choose 2) : 0 < dim :=
  lt_of_lt_of_le (by decide) (even_minimum hn h)

#print axioms even_minimum
#print axioms even_pos

theorem odd_minimum (hn : 33 ≤ n)
    (h : (support n).card ≤ dim + n^2*(n*(n-1)) + (n+1).choose 2 * (n+2).choose 2) : 1837 ≤ dim := by
  have e := odd_bound (by omega) h
  have t : 22044 ≤ (n:ℤ)^4 - 32*n^3 - 13*n^2 + 8*n := by
    clear h e
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 33 := ⟨n-33,by omega⟩
    clear hn
    push_cast
    have g : 0 ≤ 38354*(k:ℤ) + 3353*k^2 + 100*k^3 + k^4 := by positivity
    linear_combination g
  omega

theorem odd_pos (hn : 33 ≤ n)
    (h : (support n).card ≤ dim + n^2*(n*(n-1)) + (n+1).choose 2 * (n+2).choose 2) : 0 < dim :=
  lt_of_lt_of_le (by decide) (odd_minimum hn h)

#print axioms odd_minimum
#print axioms odd_pos

theorem limit_minimum (hn : 16 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + n*(n-1) + (n+1).choose 2 * (n+1).choose 2) : 184 ≤ dim := by
  have e := limit_bound (by omega) h
  have t : 2208 ≤ (n:ℤ)^4 - 14*n^3 - 25*n^2 + 26*n := by
    clear h e
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 16 := ⟨n-16,by omega⟩
    clear hn
    push_cast
    have g : 0 ≤ 4858*(k:ℤ) + 839*k^2 + 50*k^3 + k^4 := by positivity
    linear_combination g
  omega

theorem limit_pos (hn : 16 ≤ n)
    (h : (support n).card ≤ dim + n*(n-1)*(n*(n-1)) + n*(n-1) + (n+1).choose 2 * (n+1).choose 2) : 0 < dim :=
  lt_of_lt_of_le (by decide) (limit_minimum hn h)

#print axioms limit_minimum
#print axioms limit_pos
end Harborth.OrderFree
