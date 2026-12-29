import EvenStageBridge

/-! Card 202, Lemma 5(a). Complementation of the ordered row sum.
The error is the full weighted sum of vJN. Total degree kills it. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d L m n : ℕ}
def plain (u : Fin n → K) (s : K) : Func K →ₗ[K] K where
  toFun W := ∑ i, ∑ j, lagWt u i * lagWt u j * W (u i) s (u j) s
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma plain_mono (u : Fin n → K) (hu : Function.Injective u) (s : K)
    {f e g h : ℕ} (cap : f+g+3 ≤ 2*n) :
    plain u s (mono f e g h) = 0 := by
  trans (∑ i, lagWt u i * u i ^ f) * (∑ j, lagWt u j * u j ^ g) * (s^e * s^h)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,mono,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rcases show f+2 ≤ n ∨ g+2 ≤ n from by omega with hf|hg
  · rw [lagWt_sum_pow_zero hu (k:=f) (by rw [Fintype.card_fin]; omega),zero_mul,zero_mul]
  · rw [lagWt_sum_pow_zero hu (k:=g) (by rw [Fintype.card_fin]; omega),mul_zero,zero_mul]

lemma plain_half (u : Fin (2*d) → K) (hu : Function.Injective u) (s : K)
    (J : Coeff K a d L) :
    plain u s (fun x b v y => v*eval J x b v y*halfEval J x b v y) = 0 := by
  let W (r t : Atom a d L) : Func K := fun x b v y =>
    v*alt r x b v y*(term t.val.1 x b * term t.val.2 v y)
  have form : (fun x b v y => v*eval J x b v y*halfEval J x b v y) =
      ∑ r, ∑ t, (J r*J t) • W r t := by
    funext x b v y
    simp only [eval,halfEval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul,W]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  rw [form,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hr := r.property.2.1
  have ht := t.property.2.1
  unfold caps at hr ht
  let M (p q : Slot a d L) : Func K :=
    mono (p.1+t.val.1.1) (p.2+t.val.1.2) (q.1+t.val.2.1+1) (q.2+t.val.2.2)
  have expand : W r t = M r.val.1 r.val.2 - M r.val.2 r.val.1 := by
    funext x b v y; simp only [W,M,alt,term,Pi.sub_apply,mono,pow_add,pow_one]; ring
  rw [map_smul,expand,map_sub]
  unfold M
  rw [plain_mono u hu s (by omega),plain_mono u hu s (by omega),sub_zero,smul_zero]

variable [CharP K 2]
lemma ordered_half (u : Fin (2*d) → K) (hu : Function.Injective u) (s : K)
    (J : Coeff K a d L) (B : Fin (2*d) → Fin (2*d) → K)
    (adj : ∀ i j, i ≠ j → B i j + B j i = 1) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * B i j *
      ((u i + u j) * eval J (u i) s (u j) s * halfEval J (u i) s (u j) s)) =
    ∑ i, ∑ j, factor u i j * B i j * eval J (u i) s (u j) s ^ 2 := by
  let V (i j) := u j * eval J (u i) s (u j) s * halfEval J (u i) s (u j) s
  let C (i j) := lagWt u i * lagWt u j * B i j
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  trans (∑ i, ∑ j, C i j * V i j) + (∑ i, ∑ j, C i j * V j i)
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold C V factor
    rw [eval_swap J (u i) s (u j) s,← half_sum J (u i) s (u j) s,CharTwo.add_sq]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2,add_comm,add_assoc,add_left_comm]
  rw [Finset.sum_comm (f := fun i j => C i j * V j i)]
  trans plain u s (fun x b v y => v * eval J x b v y * halfEval J x b v y)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp [V,← half_sum,char2_add_self]
    have h : C i j + C j i = lagWt u i * lagWt u j := by
      unfold C
      rw [mul_comm (lagWt u j) (lagWt u i),← mul_add,adj i j e,mul_one]
    rw [← add_mul,h]
  exact plain_half u hu s J

#print axioms ordered_half
end
end Harborth.EvenStage

