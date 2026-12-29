import ThreeOdd47LiftEdge
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial
lemma edge_calcB (P : Polynomial (K a b)) (u z : K a b) (k n : ℕ) (hk : k ≤ a+b) :
    (∑ i ∈ Finset.range (n+1),
      (C (u^i * ((P.coeff (n-i)) * z * u ^ S b k)) * X ^ (i+Tm b a k) : Polynomial (K a b)).coeff a) =
    (C (z * u ^ k) * P * X ^ (k-b)).coeff n := by
  rw [coeff_mul_X_pow',coeff_C_mul]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k-b ≤ n
  · rw [if_pos h,sum_eq_single_of_mem (k-b) (mem_range.mpr (by omega))]
    · rw [if_pos (by unfold Tm;omega)]
      have e := pow_add u (k-b) (S b k)
      rw [show k-b+S b k = k by unfold S;omega] at e
      rw [e];ring
    intro i _ hi
    rw [if_neg (by unfold Tm;omega)]
  rw [if_neg h]
  apply sum_eq_zero; intro i hi
  simp only [mem_range] at hi
  rw [if_neg (by unfold Tm;omega)]

def H_B (P : Coeff a b l m) (n : ℕ) := topB (a:=a) (b:=b) (l:=l) (m:=m) (fun i => (P i).coeff n)
def edgeB (p : O a) (q : O b) : Poly a b →ₐ[K a b] Polynomial (K a b) :=
  MvPolynomial.aeval ![C (x p), C (y q), X, C (y q)]

lemma edgeB_mono (p : O a) (q : O b) (e g h d : ℕ) :
    edgeB p q (mono e g h d) = C (x p ^ e * y q ^ g * y q ^ d) * X ^ h := by
  simp [edgeB,mono];ring
lemma edgeB_v (p : O a) (q : O b) : edgeB p q v = C (y q) * X := by simp [edgeB,v]
lemma edgeB_eta (p : O a) (q : O b) : edgeB p q eta = 0 := by simp [edgeB,eta,CharTwo.add_self_eq_zero]

def lastB (P : Coeff a b l m) (p : O a) (q : O b) :=
  ∑ i, C (x p ^ i.1.val * y q ^ i.2.1.val * y q ^ i.2.2.val) * P i * X ^ (i.2.2.val-b)

lemma lastB_eq (P : Coeff a b l m) (p : O a) (q : O b) (n : ℕ) :
    (edgeB p q (convolution (H_B P) n)).coeff a = (lastB P p q).coeff n := by
  rw [convolution_sum,lastB]
  simp only [map_sum,map_mul (edgeB p q),map_pow (edgeB p q),H_B,topB,map_smul,edgeB_mono,edgeB_v,
    mul_sum,finsetSum_coeff]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [← edge_calcB (P i) (y q) (x p ^ i.1.val * y q ^ i.2.1.val) i.2.2.val n (by omega)]
  apply sum_congr rfl; intro r _
  simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow,pow_add,mul_pow]
  congr 1
  ring
lemma lastB_zero {P : Coeff a b l m} {f : Vect a b l m}
    (hf : f ∈ ker (evalB labB l m).mulVecLin) (hn : Normalized b f P)
    (p : O a) (q : O b) (n : ℕ) :
    (edgeB p q (convolution (H_B P) n)).coeff a = 0 := by
  have z : lastB P p q = 0 := by
    apply inc_inj
    rw [map_zero,← vanB hf p q,lastB,value,map_sum]
    apply sum_congr rfl;intro i _
    simp only [map_mul,map_pow,inc_emb,hn i,labB,Sum.elim_inr,mul_pow,tau,eps]
    have e := pow_add (inc (X : Polynomial (K a b))) (S b i.2.2.val) (i.2.2.val-b)
    rw [show S b i.2.2.val+(i.2.2.val-b)=i.2.2.val by unfold S;omega] at e
    rw [e];ring
  rw [lastB_eq,z,coeff_zero]
#print axioms lastB_zero
