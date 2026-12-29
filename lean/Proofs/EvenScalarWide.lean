import EvenStageEight

/-! The successor uses the triangular argument from EvenStageTri and
EvenStageDiagonal one degree earlier, on K rather than K/z. Its support
has total bound n−2. Accordingly, products use powers with sum < n. -/
namespace Harborth.EvenStage.Wide
open Harborth.Paper1 Harborth.Paper2 Polynomial Tri
noncomputable section
variable {K : Type} [Field K] {n a d : ℕ}

def WideBound (f : Tri K n) := ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n

lemma total_moment {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hb : WideBound f) (p q : ℕ) (cap : p+q < n) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ p * u j ^ q)) = 0 := by
  simp only [value,Finset.sum_mul,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : f r t = 0
  · simp [h]
  have bound := hb r t h
  trans f r t * plain u 0 (mono (r.val+p) 0 (t.val+q) 0)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,pow_add,pow_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [plain_mono u hu _ (by omega),mul_zero]

variable [CharP K 2]
lemma total_square {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hb : WideBound f) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * u i * value f (u i) (u j) ^ 2) = 0 := by
  simp only [value,CharTwo.sum_sq,Finset.mul_sum]
  rw [interchange]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : f r t = 0
  · simp [h]
  have bound := hb r t h
  trans (f r t)^2 * plain u 0 (mono (r.val*2+1) 0 (t.val*2) 0)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,pow_add,pow_zero,pow_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [plain_mono u hu _ (by omega),mul_zero]

lemma responses {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hf : Sym f) (hb : WideBound f) (T : Tournament (Fin n))
    {p q : ℕ} (cap : p+q+2 ≤ n) :
    response T u (value f) p q = response T u (value f) q p := by
  let W (i j) := lagWt u i * lagWt u j * (u i - u j) * value f (u i) (u j) *
    (u i^p * u j^q)
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  trans ∑ i, ∑ j, W i j
  · rw [← Balanced.split T W (by simp [W])]
    simp only [response,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold W
    rw [swap hf (u j) (u i),char2_sub_eq_add,char2_sub_eq_add]; ring
  trans (∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ (p+1) * u j ^ q)) -
    ∑ i, ∑ j, lagWt u i * lagWt u j * value f (u i) (u j) * (u i ^ p * u j ^ (q+1))
  · simp only [← Finset.sum_sub_distrib,W,pow_succ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [total_moment hu hb _ _ (by omega),total_moment hu hb _ _ (by omega),sub_zero]

omit [CharP K 2] in
lemma diagonal_polynomial {u : Fin n → K} (hu : Function.Injective u) (hn : 0 < n)
    {f : Tri K n} (hb : WideBound f) (hz : ∀ i, value f (u i) (u i) = 0) (v : K) :
    value f v v = 0 := by
  let F (i j : Fin n) := C (f i j) * X^(i.val+j.val)
  let P := ∑ i, ∑ j, F i j
  have he (v : K) : P.eval v = value f v v := by
    simp only [P,F,value,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,pow_add,mul_assoc]
  have h : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu
    · exact fun i => (he _).trans (hz i)
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt ?_ (show n-1 < n by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro j _
    by_cases h : f i j = 0
    · simp [F,h]
    have bound := hb i j h
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  rw [← he,h,eval_zero]



lemma square_formula {u : Fin n → K} (hu : Function.Injective u)
    {f : Tri K n} (hf : Sym f) (hb : WideBound f) (T : Tournament (Fin n)) :
    response T u (fun x y => value f x y ^ 2) 0 0 =
    ∑ i, u i * (lagWt u i * value f (u i) (u i))^2 := by
  let W (i j) := lagWt u i * lagWt u j * u i * value f (u i) (u j) ^ 2
  let V (i j) := W i j + if i = j then W i i else 0
  trans ∑ i, ∑ j, V i j
  · rw [← Balanced.split T V (by simp [V,char2_add_self])]
    unfold response
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · simp [e,V,char2_add_self]
    simp only [V,if_neg e,if_neg (Ne.symm e),add_zero,W,swap hf (u j) (u i),char2_sub_eq_add]
    ring
  · simp only [V,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have z : (∑ i, ∑ j, W i j) = 0 := total_square hu hb
    rw [z,zero_add]
    exact Finset.sum_congr rfl fun i _ => by unfold W; ring

lemma response_square {u : Fin (2*d) → K} (hu : Function.Injective u)
    {f : Tri K (2*d)} (hf : Sym f) (hb : WideBound f) (T : Tournament (Fin (2*d)))
    (diag : ∀ i < d, response T u (value f) i i = 0) :
    response T u (fun x y => value f x y ^ 2) 0 0 = 0 := by
  let W (i j : Fin (2*d)) := f i j * response T u (value f) i.val j.val
  trans ∑ i, ∑ j, W i j
  · simp only [response,pow_zero,mul_one,sq,W,Finset.mul_sum]
    rw [interchange (g := fun i j p q => f i j *
      (tourEntry (K:=K) (T.adj p q) * lagWt u p * lagWt u q *
        (u p-u q) * value f (u p) (u q) * (u p ^ i.val * u q ^ j.val)))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, value]
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have z (i) : W i i = 0 := by
    by_cases e : f i i = 0
    · simp [W,e]
    have bound := hb i i e
    unfold W; rw [diag i.val (by omega),mul_zero]
  rw [← Balanced.split T W z]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have sym : W i j = W j i := by
    unfold W
    rw [← hf i j]
    by_cases e : f i j = 0
    · simp [e]
    have bound := hb i j e
    rw [responses hu hf hb T (show i.val+j.val+2 ≤ 2*d by omega)]
  rw [sym,char2_add_self,mul_zero]

theorem alternating {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 0 < d)
    (ind : Independent u) {f : Tri K (2*d)} (hf : Sym f) (hb : WideBound f)
    (T : Tournament (Fin (2*d))) (diag : ∀ i < d, response T u (value f) i i = 0) :
    ∀ v, value f v v = 0 := by
  apply diagonal_polynomial hu (by omega) hb
  intro i
  obtain ⟨D,hD⟩ := ind i
  have z := response_square hu hf hb T diag
  rw [square_formula hu hf hb] at z
  have diff := congrArg D z
  simp only [map_sum,map_zero,D.leibniz,deriv_square,hD,smul_eq_mul,mul_zero,zero_add,
    mul_ite,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true] at diff
  have ne : lagWt u i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hu i
  by_contra bad
  exact pow_ne_zero 2 (mul_ne_zero ne bad) diff

#print axioms alternating
end
end Harborth.EvenStage.Wide
