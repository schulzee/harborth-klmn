import SpokeMomentTable

namespace Harborth.ParallelSmallOdd
open Finset
noncomputable section
variable {K V I : Type} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  {h : ℕ} {x : Fin (2*h+1) → K} (hx : Function.Injective x)
  (k : I → ℕ) (W : I → I → K)
  (bound : ∀ p q, W p q ≠ 0 → k p + k q ≤ 2*h)

include hx bound

theorem coeff_high (u : Fin (2*h+1) → I → I → V)
    (high : ∀ e : ℕ, 0 < e → e ≤ h → ∀ r < h+e,
      ∑ i, wt x r i • (∑ p, ∑ q, if k q = h+e then
        (W p q * x i ^ k p) • u i p q else 0) = 0)
    (r s : ℕ) (hrs : r+s < 2*h) (hs : s < h) :
    moment x (fun i l => radial x k W (u i) i l) r s = 0 := by
  let C (i : Fin (2*h+1)) (t : ℕ) :=
    ∑ p, ∑ q, if k q = t then (W p q * x i ^ k p) • u i p q else 0
  have expansion (i l : Fin (2*h+1)) :
      radial x k W (u i) i l = ∑ t ∈ range (2*h+1), x l ^ t • C i t := by
    unfold radial C
    simp only [smul_sum,smul_ite,smul_zero]
    rw [sum_comm (s := range (2*h+1))]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := range (2*h+1))]
    refine sum_congr rfl fun q _ => ?_
    by_cases w : W p q = 0
    · simp [w]
    have := bound _ _ w
    rw [sum_eq_single_of_mem (k q) (mem_range.mpr (by omega))]
    · rw [if_pos rfl,smul_smul,mul_comm (x l ^ k q)]
    · intro b _ ne
      exact if_neg ne.symm
  have piece (i : Fin (2*h+1)) :
      ∑ l, wt x s l • radial x k W (u i) i l =
      ∑ t ∈ range (2*h+1), (∑ l, wt x s l * x l ^ t) • C i t := by
    simp only [expansion,smul_sum,smul_smul,sum_smul]
    rw [sum_comm]
  simp only [moment,piece,smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  simp_rw [smul_comm (wt x r _) (∑ l, wt x s l * x l ^ t),← smul_sum]
  by_cases low : s+t < 2*h
  · rw [weight_power hx _ _ low.le,if_neg low.ne,zero_smul]
  have := mem_range.mp ht
  have z : ∑ i, wt x r i • C i t = 0 := by
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show h ≤ t by omega)
    rw [he]
    exact high e (by omega) (by omega) r (by omega)
  rw [z,smul_zero]

#print axioms coeff_high
end
end Harborth.ParallelSmallOdd
