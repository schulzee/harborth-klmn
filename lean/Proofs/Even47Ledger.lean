import Even47Grid
namespace Harborth.Even47
open Finset
variable {a d N : ℕ}

theorem ambient (D : B1 a d) (ha : a ≤ N) (hd : d ≤ N) (j : ℕ) :
    sigma D j ≤ 4*N^3 := by
  apply (sigma_le D j).trans
  calc
    _ ≤ 2 * (N * (N * (N+N))) := by gcongr <;> omega
    _ = _ := by ring

theorem box_cost (ha : 2 ≤ a) (hd : 2 ≤ d) (la : a ≤ N) (ld : d ≤ N) :
    (a:ℤ)*(a-1)*d*(d-1) ≤ (↑(a-1 : ℕ) : ℤ)^2 * (↑(d-1 : ℕ) : ℤ)^2 + 2*(N:ℤ)^3 := by
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have h : ((a:ℤ)-1)*(d-1)*(a+d-1) ≤ (N:ℤ)*N*(N+N) := by
    have : (1:ℤ) ≤ d := by omega
    have : (1:ℤ) ≤ a := by omega
    gcongr <;> omega
  linarith

theorem first_levels (D : B1 a d) (ha : a ≤ N) (hd : d ≤ N) :
    sigma D 0 + 2 * ∑ j ∈ Icc 1 4, sigma D j ≤ 36*N^3 := by
  have e := sum_le_card_nsmul (Icc 1 4) (sigma D) (4*N^3)
    (fun i _ => ambient D ha hd i)
  rw [Nat.card_Icc, smul_eq_mul] at e
  exact (Nat.add_le_add (ambient D ha hd 0) (Nat.mul_le_mul_left 2 e)).trans (by norm_num; omega)

/-- Charge the tail at index j to the retained space at j-4. -/
theorem tail_levels (D : B1 a d) (L P : ℕ) (hL : L ≤ N) (r : ℕ → ℕ)
    (cost : ∀ c ∈ Icc 1 L, sigma D (c+4) ≤ 2*r c + 2*(4+5*P+2*4)*N^2) :
    ∑ j ∈ Icc 1 L, sigma D j ≤ (∑ j ∈ Icc 1 4, sigma D j) +
      2*(∑ c ∈ Icc 1 L, r c) + (24+10*P)*N^3 := by
  have tail : ∑ c ∈ Icc 1 L, sigma D (c+4) ≤
      2*(∑ c ∈ Icc 1 L, r c) + (24+10*P)*N^3 := by
    apply (sum_le_sum cost).trans
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, smul_eq_mul]
    apply Nat.add_le_add_left
    calc
      _ ≤ N * (2*(4+5*P+2*4)*N^2) := by gcongr; omega
      _ = _ := by ring
  let S := (Icc 1 L).image (fun c => c+4)
  have sub : Icc 1 L ⊆ Icc 1 4 ∪ S := by
    intro i hi
    rw [mem_union]
    by_cases h : i ≤ 4
    · exact Or.inl (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)
    · exact Or.inr (mem_image.mpr ⟨i-4,mem_Icc.mpr (by have := mem_Icc.mp hi; omega),by omega⟩)
  have ds : Disjoint (Icc 1 4) S := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
    have := mem_Icc.mp hi
    have := mem_Icc.mp hc
    omega
  apply (sum_le_sum_of_subset sub).trans
  rw [sum_union ds, show ∑ i ∈ S, sigma D i = ∑ c ∈ Icc 1 L, sigma D (c+4)
    from sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e), add_assoc]
  exact Nat.add_le_add_left tail _

#print axioms first_levels
#print axioms tail_levels
#print axioms box_cost

/-- Arithmetic of Lemma 10.2. The two inputs are (7.6's retained bound)
and the dimension inequality (10.4), not consequences of this lemma. -/
theorem ledger (D : B1 a d) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (la : a ≤ N) (ld : d ≤ N) (P : ℕ) (r : ℕ → ℕ)
    (cost : ∀ c ∈ Icc 1 (min a d-1), sigma D (c+4) ≤ 2*r c + 2*(4+5*P+2*4)*N^2)
    (dim : (a-1)^2*(d-1)^2 + 2*(∑ c ∈ Icc 1 (min a d-1), r c) ≤ gridCount D) :
    (twiceSigma D : ℤ) ≤ 2*(excess D + (44+10*(P:ℤ))*N^3) := by
  have f := first_levels D la ld
  have t := tail_levels D (min a d-1) P (by omega : min a d-1 ≤ N) r cost
  have h : twiceSigma D ≤ 36*N^3 + 4*(∑ c ∈ Icc 1 (min a d-1), r c) +
      2*((24+10*P)*N^3) := by
    unfold twiceSigma
    omega
  have b := box_cost ha hd la ld
  have dim' := Int.ofNat_le.mpr dim
  have h' := Int.ofNat_le.mpr h
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at dim' h'
  unfold excess
  linarith only [b,dim',h']

#print axioms ledger
end Harborth.Even47
