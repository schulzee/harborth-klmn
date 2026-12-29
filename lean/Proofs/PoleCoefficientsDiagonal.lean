import PoleCoefficientsDivision
import EvenStageEight
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.EvenStage.Tri Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d)) {W : Func K}

def tri (W : Func K) (v : K) : Tri K (2*a+1) := fun e h =>
  ∑ f, ∑ g, probe D (f,e) (g,h) W * v^f.val * v^g.val

omit [CharP K 2] in
lemma tri_eval (w : W ∈ Loose a d L i) (v s y : K) :
    Tri.value (tri D W v) s y = W v s v y := by
  conv_rhs => rw [reconstruct D w]
  simp only [Tri.value,tri,Finset.sum_mul,Index,Fintype.sum_prod_type,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mon,mono]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext
    rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [CharP K 2] in
lemma tri_bound (w : W ∈ Loose a d L i) (v : K) : Tri.Bound (tri D W v) := by
  intro e h nz
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hf
  have cap := probe_caps D w (f,e) (g,h) (by intro z; simp [z] at hg)
  simp only [LeftCaps] at cap; omega

omit [CharP K 2] in
lemma tri_sym (w : W ∈ Loose a d L i) (sy : EvenStage.flip W = W) (v : K) :
    Tri.Sym (tri D W v) := by
  intro e h
  unfold tri
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by
    rw [← probe_flip D w (f,h) (g,e),sy]; ring

lemma odd_response {u : Fin (2*a+1) → K} (hu : Function.Injective u)
    {f : Tri K (2*a+1)} (hf : Tri.Sym f) (hb : Tri.Bound f) (T : Tournament (Fin (2*a+1)))
    (diag : ∀ i < a, response T u (Tri.value f) i i = 0) :
    response T u (fun x y => Tri.value f x y ^ 2) 0 0 = 0 := by
  let W (i j : Fin (2*a+1)) := f i j * response T u (value f) i.val j.val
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
    rw [responses hu hf hb T bound]
  rw [sym,char2_add_self,mul_zero]

theorem odd_alternating {u : Fin (2*a+1) → K} (hu : Function.Injective u) 
    (ind : Independent u) {f : Tri K (2*a+1)} (hf : Sym f) (hb : Bound f)
    (T : Tournament (Fin (2*a+1))) (diag : ∀ i < a, response T u (value f) i i = 0) :
    ∀ v, value f v v = 0 := by
  apply diagonal_polynomial hu (by omega) hb
  intro i
  obtain ⟨D,hD⟩ := ind i
  have z := odd_response hu hf hb T diag
  rw [square_formula hu hf hb] at z
  have diff := congrArg D z
  simp only [map_sum,map_zero,D.leibniz,deriv_square,hD,smul_eq_mul,mul_zero,zero_add,
    mul_ite,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true] at diff
  have ne : lagWt u i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hu i
  by_contra bad
  exact pow_ne_zero 2 (mul_ne_zero ne bad) diff

end
end Harborth.PoleCoefficients
