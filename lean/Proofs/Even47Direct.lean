import Even47Ledger
namespace Harborth.Even47
open Finset
variable {a d N : ℕ}

theorem ambient_total (D : B1 a d) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (la : a ≤ N) (ld : d ≤ N) :
    twiceSigma D ≤ 8 * min a d * N^3 := by
  have e := sum_le_card_nsmul (Icc 1 (min a d - 1)) (sigma D) (4*N^3)
    (fun i _ => ambient D la ld i)
  rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at e
  unfold twiceSigma
  apply (Nat.add_le_add (ambient D la ld 0) (Nat.mul_le_mul_left 2 e)).trans
  have eq : min a d = (min a d - 1) + 1 := by omega
  conv_rhs => rw [eq]
  ring_nf
  omega

theorem base_le (ha : 2 ≤ a) (hd : 2 ≤ d) (la : a ≤ N) (ld : d ≤ N) :
    (a:ℤ)*(a-1)*d*(d-1) ≤ (min a d : ℕ)*(N:ℤ)^3 := by
  have a1 : (1:ℤ) ≤ a := by omega
  have d1 : (1:ℤ) ≤ d := by omega
  have h : ((a:ℤ)-1)*((d:ℤ)-1) ≤ (N:ℤ)*N := by gcongr <;> omega
  have ad : (a:ℤ)*d ≤ (min a d : ℕ)*(N:ℤ) := by
    rcases le_total a d with e|e
    · rw [min_eq_left e]; gcongr
    · rw [min_eq_right e, mul_comm (a:ℤ)]; gcongr
  calc
    _ = ((a:ℤ)*d)*(((a:ℤ)-1)*((d:ℤ)-1)) := by ring
    _ ≤ ((min a d : ℕ)*(N:ℤ))*((N:ℤ)*N) :=
      mul_le_mul ad h (mul_nonneg (by omega) (by omega)) (by positivity)
    _ = _ := by ring

/-- Direct region of Theorem 3. No dimension or geometric hypotheses. -/
theorem grid_direct (D : B1 a d) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (small : min a d ≤ 10 + 2 * Nat.clog 2 (2 * (max a d)^2)) :
    (twiceSigma D : ℤ) ≤ 2 * (excess D + error (max a d)) := by
  let N := max a d
  have la : a ≤ N := le_max_left _ _
  have ld : d ≤ N := le_max_right _ _
  have h := Int.ofNat_le.mpr (ambient_total D ha hd la ld)
  have b := base_le ha hd la ld
  have c : 5 * min a d * N^3 ≤ error N := by
    unfold error
    exact Nat.mul_le_mul_right _ (by unfold N; omega)
  have e := Int.ofNat_le.mpr c
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h e
  change (twiceSigma D : ℤ) ≤ 2 * (excess D + error N)
  unfold excess
  linarith only [b,h,e, Int.natCast_nonneg (gridCount D)]

#print axioms grid_direct
end Harborth.Even47
