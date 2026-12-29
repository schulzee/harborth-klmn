import SixColumnMaster
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n a : ℕ} {W : Nodes K n} {H V P C J : Grid n K}

def Regular (W : Nodes K n) := W.b = wt W.u ∧ W.c = wt W.s
def flip (J : Grid n K) : Grid n K := fun r t i j => J t r j i
def Hor (H : Grid n K) := ∀ r t i j, H r t i j = H r t 0 j
def Vert (V : Grid n K) := ∀ r r' t i j, V r t i j = V r' t i j
def RowPair (R : Grid n K) := ∀ r t i j, R r t i j = R r t 0 0

lemma total_add (W : Nodes K n) (C P J : Grid n K) :
    total W (C+P) J = total W C J + total W P J := by
  simp only [total,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma test_add (W : Nodes K n) (C P J : Grid n K) (p q k l) :
    test W (C+P) J p q k l = test W C J p q k l + test W P J p q k l :=
  total_add _ _ _ _

lemma test_flip (W : Nodes K n) (C J : Grid n K) (p q k l) :
    test W (flip C) J p q k l = test W C (flip J) q p l k := by
  unfold test total flip
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma test_linear (W : Nodes K n) (P J : Grid n K) (p q k l) :
    test W P (raise W J) p q k l = test W P J (p+1) q k l + test W P J p (q+1) k l := by
  simp only [test,total,raise,pow_succ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma test_shift (W : Nodes K n) (P J : Grid n K) (p q k l) :
    test W P (shift W J) p q k l = step (test W P J) p q k l := by
  simp only [step,test,total,shift,pow_succ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma horizontal_zero (reg : Regular W) (hh : Hor H) (h : Cols W J (5+a))
    (p q k l : ℕ) (hp : p ≤ a) : test W H J p q k l = 0 := by
  unfold test total
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have z := (h r t).flip.right W.hu W.hb (q := p) (by omega) j
  rw [reg.1] at z
  convert congrArg (fun x => wt W.s r * wt W.s t * wt W.u j * H r t 0 j *
      W.u j ^ q * W.s r ^ k * W.s t ^ l * x) z using 1
  · simp only [M,Finset.mul_sum,Function.swap]
    exact Finset.sum_congr rfl fun i _ => by rw [hh r t i j]; ring
  · simp

lemma vertical_zero (reg : Regular W) (hv : Vert V) (h : Rows W J a)
    (p q k l : ℕ) (hk : k < a) : test W V J p q k l = 0 := by
  unfold test total
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have z := h t i j k hk
  rw [reg.2] at z
  convert congrArg (fun x => wt W.s t * wt W.u i * wt W.u j * V t t i j *
      W.u i ^ p * W.u j ^ q * W.s t ^ l * x) z using 1
  · simp only [M,Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [hv r t t i j]; ring
  · simp

lemma pair_zero (reg : Regular W) (hp : RowPair P) (h : Cols W J a)
    (p q k l : ℕ) (hb : p+q ≤ a) : test W P J p q k l = 0 := by
  unfold test total
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  have z := h r t p q hb
  rw [reg.1] at z
  convert congrArg (fun x => wt W.s r * wt W.s t * P r t 0 0 *
      W.s r ^ k * W.s t ^ l * x) z using 1
  · simp only [MM,M,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hp r t i j]; ring
  · simp
end
end Harborth.SixColumn
