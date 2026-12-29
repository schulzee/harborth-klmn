import BalancedDetector
import Mathlib.LinearAlgebra.Vandermonde

/-! Card 202, Lemma 5(e). Separate row labels after (7) and detect
the final quotient on each row over an arbitrary scalar extension. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2 Polynomial
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}

def response (T : Tournament (Fin n)) (w : Fin n → K)
    (Q : K → K → K) (p q : ℕ) :=
  ∑ i, ∑ j, tourEntry (K := K) (T.adj i j) * lagWt w i * lagWt w j *
    (w i - w j) * Q (w i) (w j) * (w i ^ p * w j ^ q)

lemma row_zero_of_response {r s : ℕ} (T : Tournament (Fin n)) (w : Fin n → K)
    (Q : BivPoly K r s) (test : ∀ p ≤ s, ∀ q ≤ r, response T w (evalBiv Q) p q = 0)
    (g : BivPoly K r s) : rowTest T w Q g = 0 := by
  have e : (Function.uncurry Q) ᵥ* biformMat T w r s = 0 := by
    funext ⟨i,j⟩
    have h : rowTest T w Q (monoBiv i j) = 0 := by
      simp only [rowTest,evalBiv_monoBiv,mul_comm (w _ ^ i.val) (w _ ^ j.val)]
      exact test _ (Nat.le_of_lt_succ j.isLt) _ (Nat.le_of_lt_succ i.isLt)
    rw [rowTest_matrix,Matrix.dotProduct_mulVec] at h
    simpa [dotProduct,monoBiv,Fintype.sum_prod_type,ite_and] using h
  rw [rowTest_matrix,Matrix.dotProduct_mulVec,e,zero_dotProduct]

def Z (T : Fin m → Tournament (Fin n)) (x : Fin m → K) (w : Fin n → K)
    (Q : Fin m → K → K → K) (p q t : ℕ) :=
  ∑ b, (lagWt x b ^ 2 * response (T b) w (Q b) p q) * x b ^ t

lemma separate_rows (T : Fin (2*a) → Tournament (Fin n)) (x : Fin (2*a) → K)
    (hx : Function.Injective x) (w : Fin n → K) (Q : Fin (2*a) → K → K → K)
    (p q : ℕ) (h : ∀ k < a, ∀ l ≤ a, Z T x w Q p q (k+l) = 0) (b : Fin (2*a)) :
    response (T b) w (Q b) p q = 0 := by
  have E : (fun b => lagWt x b ^ 2 * response (T b) w (Q b) p q) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro i
    have he := h (i.val - a) (by omega) (min i.val a) (by omega)
    rw [show i.val - a + min i.val a = i.val by omega] at he
    exact he
  have nz : lagWt x b ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hx b
  exact (mul_eq_zero.mp (congrFun E b)).resolve_left (pow_ne_zero _ nz)

theorem last_detector (hd : 2 ≤ d) (φ : GenField (2*d) (ZMod 2) →+* K)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (hx : Function.Injective x) (Q : Fin (2*a) → BivPoly K (d-1) (d-2))
    (h : ∀ p < d, ∀ q < d, ∀ k < a, ∀ l ≤ a,
      Z T x (φ ∘ genNodes (2*d) (ZMod 2)) (fun b => evalBiv (Q b)) p q (k+l) = 0) :
    Q = 0 := by
  funext b
  have det := balanced_detector (a := d-1) (b := d-2) (by omega) (by omega) (by omega) (T b)
  apply (rowTest_iff _ _).mp (extend_detector φ (T b) _ det.1) (Q b)
  apply row_zero_of_response
  intro p hp q hq
  exact separate_rows T x hx _ (fun b => evalBiv (Q b)) p q (h p (by omega) q (by omega)) b

#print axioms last_detector
end
end Harborth.EvenStage

