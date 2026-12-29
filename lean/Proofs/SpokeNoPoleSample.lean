import SpokeNoPoleCore
import ParallelSmallOddSeries
import ParallelSmallOddSpoke

namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d n : ℕ}

abbrev Tensor (K : Type) (a d : ℕ) := Fin (d+1) → Fin (d+1) → Box K a

def sample (V : Tensor K a d) (x y : K) :=
  ∑ p, ∑ q, (x ^ p.val * y ^ q.val) • V p q

def top (V : Tensor K a d) (y : K) :=
  ∑ q, y ^ q.val • V (Fin.last d) q

theorem sample_eq (V : Tensor K a d) (x y : K) : sample V x y = core V x y := by
  simp only [sample,core,series,smul_sum,smul_smul]

theorem sample_inj {x : Fin (2*d) → K} (hx : Function.Injective x) (hd : 0 < d)
    {V : Tensor K a d} (e : ∀ i j, sample V (x i) (x j) = 0) : V = 0 := by
  simp only [sample_eq,core] at e
  funext k l
  exact series_inj hx (by omega) (fun j =>
    series_inj hx (m:=d+1) (c:=fun r => series (V r) (x j)) (by omega) (fun i => e i j) k) l

lemma weight {x : Fin n → K} (hx : Function.Injective x)
    (s k : ℕ) (e : s+k < n) :
    (∑ i, wt x s i * x i ^ k) = if s+k = n-1 then 1 else 0 := by
  have t := coeff_top_eq_sum_lagrange hx (by omega) (P := Polynomial.X^(s+k))
    (by rw [Polynomial.natDegree_X_pow]; omega)
  simpa only [wt,mul_assoc,← pow_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.coeff_X_pow,eq_comm (a:=n-1)] using t.symm

lemma extract {x : Fin (2*d) → K} (hx : Function.Injective x)
    (V : Tensor K a d) (y : K) {r : ℕ} (hr : r < d) :
    (∑ i, wt x r i • sample V (x i) y) = if r+1 = d then top V y else 0 := by
  simp only [sample_eq,core,series,smul_sum]
  rw [sum_comm]
  have term (k : Fin (d+1)) :
      (∑ i, ∑ j, wt x r i • (x i ^ k.val • (y ^ j.val • V k j))) =
      (if r+k.val = 2*d-1 then (1:K) else 0) • series (V k) y := by
    simp_rw [← smul_sum,smul_smul]
    rw [← sum_smul,weight hx _ _ (by omega)]
    rfl
  simp_rw [term]
  rw [sum_eq_single_of_mem (Fin.last d) (mem_univ _)]
  · simp only [Fin.val_last,show (r+d = 2*d-1) = (r+1=d) by apply propext; omega]
    split <;> simp [top,series]
  · intro i _ ne
    have lt : i.val ≠ d := fun e => ne (Fin.ext e)
    rw [if_neg (by omega),zero_smul]


lemma sample_flip (V : Tensor K a d) (x y : K) :
    sample V x y = sample (fun i j => V j i) y x := by
  rw [sample_eq,core_flip,sample_eq]

lemma sample_total {x : Fin (2*d) → K} (hx : Function.Injective x)
    (V : Tensor K a d) (corner : V (Fin.last d) (Fin.last d) = 0)
    (r s : ℕ) (e : r+s+1 < 2*d) :
    moment x (fun i j => sample V (x i) (x j)) r s = 0 := by
  by_cases low : s+1 < d
  · apply sum_eq_zero
    intro i _
    simp_rw [sample_flip V]
    rw [extract hx _ _ (by omega),if_neg (by omega),smul_zero]
  rw [moment_flip]
  have l : r < d := by omega
  unfold moment
  simp_rw [extract hx V _ l]
  split
  · unfold top
    simp only [smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    by_cases high : i = Fin.last d
    · simp [high,corner]
    have : i.val ≠ d := fun h => high (Fin.ext h)
    rw [← sum_smul,weight hx _ _ (by omega),if_neg (by omega),zero_smul]
  · simp

#print axioms sample_total
end
end Harborth.BasePaper.Spoke.NoPole
