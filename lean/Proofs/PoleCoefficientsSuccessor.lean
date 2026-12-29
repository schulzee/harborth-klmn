import PoleCoefficientsReassemble
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1))) {W U : Func K}
    {A : Pairing K (2*a+1) (2*d)}

def testTerm (p q k : ℕ) (W : Func K) : Func K :=
  fun u s v y => (s-y) * mono p k q k u s v y * W u s v y

omit [CharP K 2] in
lemma test_exchange (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path A)
    (h : W ∈ Room a d (i+1)) {p q k : ℕ} (hpd : p ≤ d) (hq : q < d) (hk : k < a) :
    D.defect A (testTerm p q k W) = 0 := by
  let B := (D.defect A).comp (LinearMap.mul K (Func K) (fun u s v y => (s-y)*mono p k q k u s v y))
  suffices Room (K:=K) a d (i+1) ≤ LinearMap.ker B from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨f,e,g,t,hf,rfl⟩
  unfold Fits at hf
  have eq : (fun u s v y : K => (s-y)*mono p k q k u s v y) * mono f e g t =
      mono (p+f) (k+e+1) (q+g) (k+t) - mono (p+f) (k+e) (q+g) (k+t+1) := by
    funext u s v y
    simp only [Pi.mul_apply,Pi.sub_apply,mono,pow_add,pow_one]; ring
  simp only [SetLike.mem_coe,LinearMap.mem_ker,B,LinearMap.comp_apply,LinearMap.mul_apply',
    eq,map_sub]
  rw [D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),sub_zero]

lemma path_zero (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path A)
    (hl : D.lift = lift D.matrix A) (h : W ∈ Room a d (i+1)) (sy : EvenStage.flip W = W)
    (div : U = fun u s v y => (u-v)*W u s v y) (test : Tests D U a)
    (edge : ∀ p ≤ d, ∀ q < d, raw D p q (a-1) (a-1) U = 0)
    {p q k : ℕ} (hcase : p=q ∨ p=q+1) (hq : q < d) (hk : k < a) :
    D.quad D.matrix (testTerm p q k W) = 0 := by
  have ex := test_exchange D ho adj hp h (p:=p) (by omega) hq hk
  have eq : EvenStage.flip (testTerm p q k W) = testTerm q p k W := by
    funext u s v y
    change (y-s)*mono p k q k v y u s * EvenStage.flip W u s v y = _
    rw [sy,show y-s = s-y by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
    unfold testTerm mono; ring
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,eq,
    ← hl,sub_eq_zero] at ex
  rw [ex]
  change raw D p q k k W + raw D q p k k W = 0
  rcases hcase with rfl|rfl
  · exact CharTwo.add_self_eq_zero _
  rw [← CharTwo.sub_eq_add,shift,← div]
  by_cases b : k+2 ≤ a
  · exact test q q k k (by omega) (by omega) b hk.le
  rw [show k = a-1 by omega]
  exact edge q hq.le q hq

omit [CharP K 2] in
lemma test_common (ord : Ordered D T) (cross : ZeroCross D W) (p q k : ℕ) :
    D.quad D.matrix (testTerm p q k W) =
    Z T D.u D.x (fun j s y => W (D.u j) s (D.u j) y) k k (p+q) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,testTerm,mono,Z,response,lagWt_eq_lagrangeWeight,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · by_cases h : b = c
    · simp [h]
    rw [ord j b c h]; ring
  intro l _ h
  by_cases bc : b = c
  · simp [bc]
  by_cases x : D.bit b j c l = true
  · simp [cross b j c l bc h.symm x]
  simp [Data.matrix,x]
end
end Harborth.PoleCoefficients
