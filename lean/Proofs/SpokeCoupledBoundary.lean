import SpokeCoupledJet
namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d : ℕ} (G : Grid K (2*a+1) (2*d)) (N : ℕ)

def slot (x y : ℕ) (i : Fin (2*a+1)) (j : Fin (2*d)) :=
  baseJet G N i j * C (G.t j ^ x * G.s i ^ y)
def rowSum (x y : ℕ) (i : Fin (2*a+1)) := ∑ j, slot G N x y i j
def colSum (x y : ℕ) (j : Fin (2*d)) := ∑ i, slot G N x y i j

variable [CharP K 2]
lemma recurrence (x y : ℕ) (i : Fin (2*a+1)) (j : Fin (2*d)) :
    Agree N ((1+X) * slot G N (x+1) y i j + slot G N x (y+1) i j)
      (C (((den G.s i)⁻¹ * G.s i ^ y) * ((den G.t j)⁻¹ * G.t j ^ x))) := by
  have e := (base_agree G N i j).mul (C (G.t j^x * G.s i^y))
  unfold slot
  simp only [map_mul,pow_succ,map_pow] at e ⊢
  convert e using 1 <;> ring

lemma row_step (x y : ℕ) (hx : x+2 ≤ 2*d) (i : Fin (2*a+1)) :
    Agree N ((1+X) * rowSum G N (x+1) y i) (C (G.s i) * rowSum G N x y i) := by
  have eq : C (G.s i) * rowSum G N x y i = rowSum G N x (y+1) i := by
    unfold rowSum
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [slot,pow_succ,map_mul]; ring
  rw [eq]
  intro n hn
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← coeff_add]
  unfold rowSum
  rw [mul_sum,← sum_add_distrib,finsetSum_coeff]
  simp_rw [recurrence G N x y i _ n hn]
  rw [← finsetSum_coeff,← map_sum,← mul_sum,moment _ G.ht x (by simpa using hx)]
  simp

lemma col_step (x y : ℕ) (hy : y+2 ≤ 2*a+1) (j : Fin (2*d)) :
    Agree N (colSum G N x (y+1) j) ((1+X) * C (G.t j) * colSum G N x y j) := by
  have eq : C (G.t j) * colSum G N x y j = colSum G N (x+1) y j := by
    unfold colSum
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [slot,pow_succ,map_mul]; ring
  rw [mul_assoc,eq]
  intro n hn
  rw [eq_comm,← sub_eq_zero,CharTwo.sub_eq_add,← coeff_add]
  unfold colSum
  rw [mul_sum,← sum_add_distrib,finsetSum_coeff]
  simp_rw [recurrence G N x y _ j n hn]
  rw [← finsetSum_coeff,← map_sum,← sum_mul,moment _ G.hs y (by simpa using hy)]
  simp

lemma row_many (x y k : ℕ) (hx : x+k < 2*d) (i : Fin (2*a+1)) :
    Agree N ((1+X)^k * rowSum G N (x+k) y i) (C (G.s i)^k * rowSum G N x y i) := by
  induction k with
  | zero => exact fun _ _ => by simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← Nat.add_assoc, mul_assoc,mul_comm ((1+X)^k)]
    refine ((row_step G N (x+k) y (by omega) i).mul _).trans ?_
    convert (ih (by omega)).mul (C (G.s i)) using 1 <;> ring

lemma col_many (x y k : ℕ) (hy : y+k ≤ 2*a) (j : Fin (2*d)) :
    Agree N (colSum G N x (y+k) j) (((1+X)*C (G.t j))^k * colSum G N x y j) := by
  induction k with
  | zero => exact fun _ _ => by simp
  | succ k ih =>
    rw [pow_succ,← Nat.add_assoc]
    refine (col_step G N x (y+k) (by omega) j).trans ?_
    convert (ih (by omega)).mul ((1+X)*C (G.t j)) using 1 <;> ring

lemma row_return (x y j : ℕ) (hx : x < d) (hj : j ≤ a+d) (i : Fin (2*a+1)) :
    Agree N (∑ t, ret G N x y j (i,t))
      (weight G N x y (.inl i) * face G j (.inl i)) := by
  have e : (∑ t, ret G N x y j (i,t)) =
      rowSum G N (x+min j d) y i * C (G.s i)^(j-d) := by
    unfold rowSum
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by simp only [ret,slot,map_mul,map_pow,pow_add]; ring
  have ii : Agree N ((1+X)*jet N (1:K)) 1 := by simpa using inv_agree N (1:K)
  have eq : (∑ t, ret G N x y 0 (i,t)) = rowSum G N x y i := by
    simp [rowSum,ret,slot]
  rw [e,weight,eq,face,Sum.elim_inl,Grid.w,Sum.elim_inl]
  have he : a+d-j+(j-d) = a+d-min j d := by omega
  rw [he,map_pow]
  have c := (ii.pow (a+d)).mul (rowSum G N (x+min j d) y i * C (G.s i)^(j-d))
  rw [one_pow,one_mul,mul_pow] at c
  refine c.symm.trans ?_
  have h1 : (1+X : K[X])^(a+d) = (1+X)^min j d * (1+X)^(a+d-min j d) := by
    rw [← pow_add,show min j d + (a+d-min j d) = a+d by omega]
  have h2 : C (G.s i)^j = C (G.s i)^min j d * C (G.s i)^(j-d) := by
    rw [← pow_add,show min j d + (j-d) = j by omega]
  rw [h1,h2]
  convert (row_many G N x y (min j d) (by omega) i).mul
    ((1+X)^(a+d-min j d) * jet N 1 ^ (a+d) * C (G.s i)^(j-d)) using 1 <;> ring

lemma col_return (x y j : ℕ) (hy : y ≤ a) (hj : j ≤ a+d) (t : Fin (2*d)) :
    Agree N (∑ i, ret G N x y j (i,t))
      (weight G N x y (.inr t) * face G j (.inr t)) := by
  have e : (∑ i, ret G N x y j (i,t)) =
      colSum G N x (y+(j-d)) t * C (G.t t)^(min j d) := by
    unfold colSum
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by simp only [ret,slot,map_mul,map_pow,pow_add]; ring
  have eq : (∑ i, ret G N x y 0 (i,t)) = colSum G N x y t := by
    simp [colSum,ret,slot]
  rw [e,weight,eq,face,Sum.elim_inr,Grid.w,Sum.elim_inr,map_pow]
  have h2 : C (G.t t)^j = C (G.t t)^min j d * C (G.t t)^(j-d) := by
    rw [← pow_add,show min j d + (j-d) = j by omega]
  rw [h2]
  convert (col_many G N x y (j-d) (by omega) t).mul (C (G.t t)^min j d) using 1
  rw [mul_pow]; ring
end
end Harborth.BasePaper.Spoke.Coupled
