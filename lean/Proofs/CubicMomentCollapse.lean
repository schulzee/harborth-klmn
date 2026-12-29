import CubicMomentDefs
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable (D : Data K 11 8) (r : Fin 11) (t : Fin 8) (η : Fin 11 → Fin 8 → Bool)

lemma low_sum {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) {f : ℕ} (hf : f+2 ≤ n) :
    ∑ i, lagrangeWeight x i * x i^f = 0 := by
  open Polynomial in
    simpa using sum_lagrange_eq_zero hx (by omega) (P:=X^f)
      (by rw [natDegree_X_pow]; omega)

def horizontal (D : Data K 11 8) (t : Fin 8) : Pairing K 11 8 := fun p _ q j => D.matrix p t q j

lemma reduce_mono (f e g h : ℕ) (he : e ≤ 9) :
    D.quad (EvenStage.lift D.matrix (root r t)) (mono f e g h) =
      D.quad (horizontal D t) (mono f e g h) := by
  apply sub_eq_zero.mp
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  convert congrArg (fun z => z * (lagrangeWeight D.x q * lagrangeWeight D.u i *
    lagrangeWeight D.u j * (D.matrix r i q j - D.matrix r t q j) *
      D.u i^f * D.u j^g * D.x q^h)) (low_sum D.hx (f:=e) (by omega)) using 1
  · rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [lift_root]; unfold horizontal mono; ring
  · rw [zero_mul]

lemma collapse_mono (col : Collapse D t η)
    (f e g h : ℕ) (he : e ≤ 9) (hfg : f+g ≤ 13) (hfh : 7 ≤ f → h ≤ 9) :
    D.quad (EvenStage.lift D.matrix (root r t)) (mono f e g h) =
      correction D η (mono f e g h) := by
  rw [reduce_mono D r t f e g h he]
  let W := fun p j q => ∑ i, lagrangeWeight D.u i *
    mono f e g h (D.u i) (D.x p) (D.u j) (D.x q)
  let A := ∑ i, lagrangeWeight D.u i * D.u i^f
  have eq (p j q) : W p j q = A * D.x p^e * D.u j^g * D.x q^h := by
    simp only [A,W,mono,sum_mul,mul_assoc]
  have hz (p j q) (hf : f ≤ 6) : W p j q = 0 := by
    rw [eq,show A = 0 from low_sum D.hu (by omega),zero_mul,zero_mul,zero_mul]
  have rows (j q) : ∑ p, lagrangeWeight D.x p * W p j q = 0 := by
    simp only [eq]
    convert congrArg (fun z => A * z * D.u j^g * D.x q^h) (low_sum D.hx (f:=e) (by omega)) using 1
    · rw [mul_sum,sum_mul,sum_mul]; exact sum_congr rfl fun _ _ => by ring
    · simp
  have cols (p q) : ∑ j, lagrangeWeight D.u j * W p j q = 0 := by
    by_cases hf : f ≤ 6
    · simp [fun j => hz p j q hf]
    simp only [eq]
    convert congrArg (fun z => A * D.x p^e * z * D.x q^h) (low_sum D.hu (f:=g) (by omega)) using 1
    · conv_rhs => rw [mul_sum,Finset.sum_mul (s:=univ) (f:=fun j => A * D.x p^e * (lagrangeWeight D.u j * D.u j^g))]
      exact sum_congr rfl fun _ _ => by ring
    · simp
  have last (p j) : ∑ q, lagrangeWeight D.x q * W p j q = 0 := by
    by_cases hf : f ≤ 6
    · simp [fun q => hz p j q hf]
    simp only [eq]
    convert congrArg (fun z => A * D.x p^e * D.u j^g * z) (low_sum D.hx (f:=h) (by omega)) using 1
    · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · simp
  refine Eq.trans ?_ (col W rows cols last)
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,W,mul_sum,horizontal]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms collapse_mono
end
end Harborth.BasePaper.Spoke.Cubic
