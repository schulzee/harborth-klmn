import EvenStageDiagonal

/-! Card 202, Lemma 5(c), row square. For any half A of Q on the
common row, the error in replacing uQ² by zQA has full moment zero.
The upper triangle is one choice. -/
namespace Harborth.EvenStage.Tri
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n : ℕ}

def upper (f : Tri K n) : Tri K n := fun i j => if j < i then f i j else 0

omit [CharP K 2] in
lemma upper_eval {f : Tri K n} (hf : Sym f) (hz : ∀ i, f i i = 0) (u v : K) :
    value f u v = value (upper f) u v + value (upper f) v u := by
  unfold value
  rw [Finset.sum_comm (f:=fun i j => upper f i j * v^i.val * u^j.val)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [upper,h,not_lt_of_ge h.le,hf i j]; ring
  · subst j; simp [upper,hz]
  · simp [upper,h,not_lt_of_ge h.le]

omit [CharP K 2] in
lemma product_moment {u : Fin n → K} (hu : Function.Injective u)
    {f A : Tri K n} (hb : Bound f) (ha : Bound A) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u j * value A (u i) (u j))) = 0 := by
  have e (i j : Fin n) :
      u j * value A (u i) (u j) =
      ∑ p, ∑ q, A p q * (u i ^ p.val * u j ^ (q.val+1)) := by
    simp only [value,Finset.mul_sum,pow_succ]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [e,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases z : A p q = 0
  · simp [z]
  have cap := ha p q z
  rw [← mul_zero (A p q),← total_moment hu hb p.val (q.val+1) (by omega)]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def rowSq (T : Tournament (Fin n)) (u : Fin n → K) (f : Tri K n) :=
  ∑ i, ∑ j, tourEntry (K:=K) (T.adj i j) * factor u i j * value f (u i) (u j) ^ 2

lemma row_expansion {u : Fin n → K} (hu : Function.Injective u)
    {f A : Tri K n} (hf : Sym f) (hb : Bound f) (ha : Bound A)
    (half : ∀ x y, value f x y = value A x y + value A y x)
    (T : Tournament (Fin n)) :
    rowSq T u f = ∑ i, ∑ j, A i j * response T u (value f) i.val j.val := by
  let W (i j) := lagWt u i * lagWt u j * value f (u i) (u j) * (u j * value A (u i) (u j))
  have hz : (∑ i, ∑ j, W i j) = 0 := product_moment hu hb ha
  have hdiag (i) : W i i = 0 := by simp [W,half,char2_add_self]
  rw [← Balanced.split T W hdiag] at hz
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add,← hz]
  simp only [rowSq,response,Finset.mul_sum]
  rw [interchange (g:=fun i j p q => A i j * (tourEntry (K:=K) (T.adj p q) * lagWt u p *
    lagWt u q * (u p-u q) * value f (u p) (u q) * (u p^i.val * u q^j.val)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : (∑ p, ∑ q, A p q * (tourEntry (K:=K) (T.adj i j) * lagWt u i *
      lagWt u j * (u i-u j) * value f (u i) (u j) * (u i^p.val * u j^q.val))) =
      tourEntry (K:=K) (T.adj i j) * lagWt u i * lagWt u j * (u i-u j) *
        value f (u i) (u j) * value A (u i) (u j) := by
    conv => rhs; arg 2; unfold value
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  unfold W factor
  rw [swap hf (u j) (u i),half (u i) (u j),CharTwo.add_sq,char2_sub_eq_add]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2,add_comm,add_assoc,add_left_comm]

#print axioms row_expansion
end
end Harborth.EvenStage.Tri

