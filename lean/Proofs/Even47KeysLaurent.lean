import Even47KeysStep
import Even47Laurent
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Harborth.EvenStage.General
noncomputable section
variable {a d p : ℕ}
set_option maxHeartbeats 1000000

theorem atom_moment (hp : p+2 ≤ 2*d) (j n q : ℕ) (v : K a d) :
    (∑ i : A d, weight u i * u i ^ p * atomPart j n (u i) v * v ^ q) =
      Compare.part (Compare.free u v) j (n+p) q := by
  cases j with
  | zero =>
    have he (x : K a d) : atomPart 0 n x v = x^n := by
      simp only [atomPart,Nat.zero_le,if_true,Nat.sub_zero,polyPart]
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp [series_zero]
      · intro w _ h; simp [series,h]
    simp only [he,Compare.part,Compare.free,sum_mul,pow_add]
    apply sum_congr rfl; intro i _; ring
  | succ j =>
    by_cases h : j+1 ≤ n
    · rw [Compare.part_expansion]
      simp only [atomPart,h,if_true,polyPart,mul_sum,sum_mul,Compare.series_coeff]
      rw [sum_comm]
      refine Eq.trans ?_ (sum_subset (f:=fun w => ((j+w).choose w : K a d) *
        Compare.free u v (n+p-(j+1)-w) (q+w))
        (range_mono (by omega : n-(j+1)+1 ≤ n+p-j)) ?_)
      · apply sum_congr rfl; intro w hw
        simp only [mem_range] at hw
        rw [show n+p-(j+1)-w=p+(n-(j+1)-w) by omega]
        simp only [Compare.free,pow_add,mul_sum,sum_mul,series,Nat.succ_ne_zero,if_false,
          Nat.add_sub_cancel]
        apply sum_congr rfl; intro i _; ring
      · intro w hw hn
        simp only [mem_range] at hw hn
        rw [Compare.threshold u_injective v _ _ (by omega),mul_zero]
    · rw [Compare.shorten u_injective,show n+p-j-(2*d-1)=0 by omega]
      simp [atomPart,h]

#print axioms atom_moment
end
end Harborth.Even47.Ordered
