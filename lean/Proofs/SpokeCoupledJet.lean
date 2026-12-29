import SpokeCoupledDefs
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h N n : ℕ}

def Agree (N : ℕ) (p q : K[X]) := ∀ n ≤ N, p.coeff n = q.coeff n

variable {p q r : K[X]}
lemma Agree.symm (e : Agree N p q) : Agree N q p := fun n h => (e n h).symm
lemma Agree.trans (e : Agree N p q) (f : Agree N q r) : Agree N p r :=
  fun n h => (e n h).trans (f n h)
lemma Agree.mul (e : Agree N p q) (r : K[X]) : Agree N (p*r) (q*r) := by
  intro n h
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro i hi
  have := mem_antidiagonal.mp hi
  rw [e _ (by omega : i.1 ≤ N)]

lemma Agree.pow (e : Agree N p q) (m : ℕ) : Agree N (p^m) (q^m) := by
  induction m with
  | zero => exact fun _ _ => by simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    refine (ih.mul p).trans ?_
    rw [mul_comm,mul_comm (q^m)]
    exact e.mul _

lemma jet_coeff (x : K) (hn : n ≤ N) : (jet N x).coeff n = x^n := by
  unfold jet
  rw [finsetSum_coeff,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_mul_C,coeff_X_pow]; simp
  · intro i _ hi
    rw [coeff_mul_C,coeff_X_pow]
    simp [Ne.symm hi]

variable [CharP K 2]
lemma inv_agree (N : ℕ) (x : K) :
    Agree N ((1 + X * C x) * jet N x) 1 := by
  intro n hn
  rw [add_mul,one_mul,mul_assoc,coeff_add,jet_coeff x hn]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul,coeff_C_mul,jet_coeff _ (by omega),pow_succ',CharTwo.add_self_eq_zero]
    rw [coeff_one]; simp

variable (G : Grid K (2*a+1) (2*d))
lemma base_agree (N : ℕ) (i : Fin (2*a+1)) (j : Fin (2*d)) :
    Agree N (((1+X) * C (G.t j) + C (G.s i)) * baseJet G N i j)
      (C ((den G.s i)⁻¹ * (den G.t j)⁻¹)) := by
  have h := inv_agree N (G.t j / (G.t j + G.s i))
  have ne : G.t j + G.s i ≠ 0 := by
    rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr (G.diff i j).symm
  have e : (1+X) * C (G.t j) + C (G.s i) =
      (1 + X * C (G.t j / (G.t j + G.s i))) * C (G.t j + G.s i) := by
    rw [add_mul 1 (X * _),mul_assoc X,← map_mul,div_mul_cancel₀ _ ne,map_add]; ring
  rw [baseJet,e,mul_comm (C (G.base i j)),mul_mul_mul_comm,← map_mul]
  have f : (G.t j + G.s i) * G.base i j = (den G.s i)⁻¹ * (den G.t j)⁻¹ := by
    unfold Grid.base; field_simp
  rw [f]
  convert h.mul (C ((den G.s i)⁻¹ * (den G.t j)⁻¹)) using 1 <;> ring
end
end Harborth.BasePaper.Spoke.Coupled
