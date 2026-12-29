import ThreeOdd47LiftGoal
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial

lemma convolution_sum (H : ℕ → Poly a b) (n : ℕ) :
    convolution H n = ∑ i ∈ Finset.range (n+1), v^i * H (n-i) := by
  induction n with
  | zero => simp [convolution]
  | succ n ih =>
    rw [sum_range_succ',convolution,ih,mul_sum]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc]
    rw [add_comm]

lemma edge_calc (P : Polynomial (K a b)) (u z : K a b) (k n : ℕ) (hk : k ≤ a+b) :
    (∑ i ∈ Finset.range (n+1),
      (C (u^i * ((P.coeff (n-i)) * z * u ^ S a k)) * X ^ (i+Tm a b k) : Polynomial (K a b)).coeff b) =
    (C (z * u ^ k) * P * X ^ (k-a)).coeff n := by
  rw [coeff_mul_X_pow',coeff_C_mul]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k-a ≤ n
  · rw [if_pos h,sum_eq_single_of_mem (k-a) (mem_range.mpr (by omega))]
    · rw [if_pos (by unfold Tm;omega)]
      have e := pow_add u (k-a) (S a k)
      rw [show k-a+S a k = k by unfold S;omega] at e
      rw [e];ring
    intro i _ hi
    rw [if_neg (by unfold Tm;omega)]
  rw [if_neg h]
  apply sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  rw [if_neg (by unfold Tm;omega)]

def H_A (P : Coeff a b l m) (n : ℕ) := topA (a:=a) (b:=b) (l:=l) (m:=m) (fun i => (P i).coeff n)
def edgeA (p : O a) (q : O b) : Poly a b →ₐ[K a b] Polynomial (K a b) :=
  MvPolynomial.aeval ![C (x p), C (y q), C (x p), X]

lemma edgeA_mono (p : O a) (q : O b) (e g h d : ℕ) :
    edgeA p q (mono e g h d) = C (x p ^ e * y q ^ g * x p ^ h) * X ^ d := by
  simp [edgeA,mono]
lemma edgeA_v (p : O a) (q : O b) : edgeA p q v = C (x p) * X := by simp [edgeA,v]
lemma edgeA_xi (p : O a) (q : O b) : edgeA p q xi = 0 := by simp [edgeA,xi,CharTwo.add_self_eq_zero]

def lastA (P : Coeff a b l m) (p : O a) (q : O b) :=
  ∑ i, C (x p ^ i.1.val * y q ^ i.2.1.val * x p ^ i.2.2.val) * P i * X ^ (i.2.2.val-a)

lemma lastA_eq (P : Coeff a b l m) (p : O a) (q : O b) (n : ℕ) :
    (edgeA p q (convolution (H_A P) n)).coeff b = (lastA P p q).coeff n := by
  rw [convolution_sum,lastA]
  simp only [map_sum,map_mul (edgeA p q),map_pow (edgeA p q),H_A,topA,map_smul,edgeA_mono,edgeA_v,
    mul_sum,finsetSum_coeff]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [← edge_calc (P i) (x p) (x p ^ i.1.val * y q ^ i.2.1.val) i.2.2.val n (by omega)]
  apply sum_congr rfl; intro r _
  simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow,pow_add,mul_pow]
  congr 1
  ring
theorem vanA {z : T a b → Ext a b} {f : Vect a b l m}
    (hf : f ∈ ker (evalA z l m).mulVecLin) (p : O a) (q : O b) :
    value z f p q (.inl p) = 0 := by
  let U := (evalA z l m).mulVecLin f
  have hU : U = 0 := hf
  have e : value z f p q (.inl p) =
      ∑ r : Fin m, emb a b (y q) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,evalA,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]


lemma lastA_zero {P : Coeff a b l m} {f : Vect a b l m}
    (hf : f ∈ ker (evalA labA l m).mulVecLin) (hn : Normalized a f P)
    (p : O a) (q : O b) (n : ℕ) :
    (edgeA p q (convolution (H_A P) n)).coeff b = 0 := by
  have z : lastA P p q = 0 := by
    apply inc_inj
    rw [map_zero,← vanA hf p q,lastA,value,map_sum]
    apply sum_congr rfl;intro i _
    simp only [map_mul,map_pow,inc_emb,hn i,labA,Sum.elim_inl,mul_pow,tau,eps]
    have e := pow_add (inc (X : Polynomial (K a b))) (S a i.2.2.val) (i.2.2.val-a)
    rw [show S a i.2.2.val+(i.2.2.val-a)=i.2.2.val by unfold S;omega] at e
    rw [e];ring
  rw [lastA_eq,z,coeff_zero]
#print axioms lastA_zero
