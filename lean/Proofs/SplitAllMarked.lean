import SplitAllQuotient
import SplitAllPairing
/-! Proposition 6, explicit symbolic lower bound on the crossing kernel. -/
namespace Harborth.SplitAll.Marked
open Harborth.Paper1 Harborth.Paper2 Harborth.Paper2.Balanced Harborth.EvenStage
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {n d : ℕ}
set_option maxHeartbeats 2000000

def rootsPoly (x : Fin n → K) (S : Finset (Fin n)) := ∏ i ∈ S, (X - C (x i))

lemma vanish (x : Fin n → K) (hx : Function.Injective x) (S : Finset (Fin n)) (j : Fin n) :
    (rootsPoly x S).eval (x j) = 0 ↔ j ∈ S := by
  simp [rootsPoly,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx.eq_iff]

lemma wedge_box (P Q : K[X]) (p : P.natDegree < d) (q : Q.natDegree < d) :
    Box d d (fun s t => P.eval s * Q.eval t + Q.eval s * P.eval t) := by
  have single (U V : K[X]) (u : U.natDegree < d) (v : V.natDegree < d) :
      Box d d (fun s t => U.eval s * V.eval t) := by
    refine ⟨fun i => U.coeff i.1.val * V.coeff i.2.val,fun s t => ?_⟩
    dsimp only
    rw [eval_eq_sum_range' u,eval_eq_sum_range' v,Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact (single P Q p q).add (single Q P q p)

abbrev R := Fin 19
abbrev J := Fin 16
def firstRows := univ.filter fun p : R => p.val < 6
def lastRows := univ.filter fun p : R => 9 ≤ p.val ∧ p.val < 16
def firstCols := univ.filter fun i : J => i.val < 8
def lastCols := univ.filter fun i : J => 8 ≤ i.val

def F (s : R → K) := rootsPoly s firstRows
def H (s : R → K) := rootsPoly s lastRows
def G (s : R → K) := F s * (C ((F s).eval (s 17) * (H s).eval (s 18)) * (X - C (s 17)) +
    C ((F s).eval (s 18) * (H s).eval (s 17)) * (X - C (s 18)))
def rows (s : R → K) (x y : K) :=
  (G s).eval x * (H s).eval y + (H s).eval x * (G s).eval y

lemma deg (x : Fin n → K) (S : Finset (Fin n)) : (rootsPoly x S).natDegree ≤ S.card := by
  apply (natDegree_prod_le S _).trans
  simp

lemma rows_box (s : R → K) : Box 8 8 (rows s) := by
  have f : (F s).natDegree ≤ 6 := (deg s firstRows).trans (by decide)
  have h : (H s).natDegree ≤ 7 := (deg s lastRows).trans (by decide)
  apply wedge_box (G s) (H s) _ (by omega)
  apply lt_of_le_of_lt natDegree_mul_le
  apply Nat.lt_succ_of_le
  refine Nat.add_le_add f (show _ ≤ 1 from ?_)
  apply (natDegree_add_le _ _).trans; apply max_le
  all_goals exact (natDegree_C_mul_le _ _).trans (by simp)

variable [CharP K 2]

lemma special (s : R → K) : rows s (s 17) (s 18) = 0 := by
  simp only [rows,G,eval_mul,eval_C,eval_X,Polynomial.eval_add,eval_sub,sub_self,mul_zero,zero_add,
    add_zero]
  simp only [CharTwo.sub_eq_add]
  rw [add_comm (s 18) (s 17)]
  apply CharTwo.add_eq_zero.mpr
  ring

lemma nonzero (s : R → K) (hs : Function.Injective s) : rows s (s 17) (s 0) ≠ 0 := by
  have f0 : (F s).eval (s 0) = 0 := (vanish s hs firstRows 0).mpr (by decide)
  have f17 : (F s).eval (s 17) ≠ 0 := mt (vanish s hs firstRows 17).mp (by decide)
  have f18 : (F s).eval (s 18) ≠ 0 := mt (vanish s hs firstRows 18).mp (by decide)
  have h17 : (H s).eval (s 17) ≠ 0 := mt (vanish s hs lastRows 17).mp (by decide)
  have h0 : (H s).eval (s 0) ≠ 0 := mt (vanish s hs lastRows 0).mp (by decide)
  simp only [rows,G,eval_mul,eval_C,eval_X,Polynomial.eval_add,eval_sub,sub_self,f0,mul_zero,zero_mul,
    zero_add,add_zero]
  exact mul_ne_zero (mul_ne_zero f17 (mul_ne_zero (mul_ne_zero f18 h17)
    (sub_ne_zero.mpr (hs.ne (by decide))))) h0

#print axioms nonzero
end
end Harborth.SplitAll.Marked
