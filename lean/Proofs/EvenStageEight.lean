import EvenStageRowSquare

/-! Card 202, Lemma 5(c). Apply the diagonal argument to all rows and
assemble the upper-triangle expansion (8). C records any finite list
of coefficients of the restrictions a_{pq}(s,s). -/
namespace Harborth.EvenStage.Tri
open Harborth.Paper1 Harborth.Paper2 Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d m n : ℕ}

lemma diagonal_coeff {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hf : Sym f) (T : Tournament (Fin n))
    (diag : ∀ v, value f v v = 0) (r : Fin n) : f r r = 0 := by
  let P : K[X] := ∑ i, C (f i i) * X^i.val
  have ev (v : K) : P.eval (v^2) = 0 := by
    let W (i j) := if i = j then 0 else f i j * v^i.val * v^j.val
    have z : (∑ i, ∑ j, W i j) = 0 := by
      rw [← Balanced.split T W (by simp [W])]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have eq : W i j = W j i := by
        by_cases h : i = j
        · rw [h]
        simp only [W,if_neg h,if_neg (Ne.symm h),hf i j]; ring
      rw [eq,char2_add_self,mul_zero]
    conv => lhs; rw [← add_zero (P.eval _),← z]
    rw [← diag v]
    simp only [P,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,value,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply eq_sub_iff_add_eq.mp
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [W]; rw [← pow_mul,mul_comm 2 i.val,pow_mul]; ring
    · intro j _ ne
      simp [W,Ne.symm ne]
  have h : P = 0 := by
    have inj : Function.Injective (fun i => (u i)^2) :=
      fun _ _ eq => hu (square_injective eq)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj (fun i => ev (u i))
    rw [Fintype.card_fin]
    have := r.isLt
    refine lt_of_le_of_lt ?_ (show n-1 < n by omega)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  have hz : P.coeff r.val = 0 := by rw [h,coeff_zero]
  unfold P at hz
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at hz
  · simpa using hz
  · intro i _ hi
    have ne : r.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [coeff_C_mul,coeff_X_pow,ne]

def S (T : Fin m → Tournament (Fin n)) (x : Fin m → K) (u : Fin n → K)
    (f : Fin m → Tri K n) := ∑ b, lagWt x b ^ 2 * x b * rowSq (T b) u (f b)

theorem all_rows {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 0 < d)
    (ind : Independent u) (T : Fin (2*a) → Tournament (Fin (2*d)))
    {f : Fin (2*a) → Tri K (2*d)} (hf : ∀ b, Sym (f b)) (hb : ∀ b, Bound (f b))
    (diag : ∀ i < d, ∀ t < 2*a, Z T x u (fun b => value (f b)) i i t = 0) :
    ∀ b v, value (f b) v v = 0 := by
  intro b
  apply alternating hu hd ind (hf b) (hb b) (T b)
  intro i hi
  exact separate_rows T x hx u (fun b => value (f b)) i i
    (fun k hk l hl => diag i hi _ (by omega)) b

theorem equation_eight {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 0 < d)
    (ind : Independent u) (T : Fin (2*a) → Tournament (Fin (2*d)))
    {f : Fin (2*a) → Tri K (2*d)} (hf : ∀ b, Sym (f b)) (hb : ∀ b, Bound (f b))
    (diag : ∀ i < d, ∀ t < 2*a, Z T x u (fun b => value (f b)) i i t = 0)
    (C : Fin (2*d) → Fin (2*d) → Fin m → K)
    (co : ∀ b p q, q < p → f b p q = ∑ t, C p q t * x b ^ t.val) :
    S T x u f = ∑ p, ∑ q, if q < p then
      ∑ t, C p q t * Z T x u (fun b => value (f b)) p.val q.val (t.val+1) else 0 := by
  have di := all_rows hx hu hd ind T hf hb diag
  have sq (b) : rowSq (T b) u (f b) = ∑ p, ∑ q, upper (f b) p q *
      response (T b) u (value (f b)) p.val q.val := by
    apply row_expansion hu (hf b) (hb b) _ (upper_eval (hf b) (diagonal_coeff hu (hf b) (T b) (di b)))
    intro i j ne
    exact hb b i j (by intro h; simp [upper,h] at ne)
  simp only [S,sq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q < p
  · simp only [upper,if_pos h,co _ p q h,Z,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by rw [pow_succ]; ring
  · simp [upper,h]

#print axioms all_rows
#print axioms equation_eight
end
end Harborth.EvenStage.Tri

