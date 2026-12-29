import Even47Leading
import Even47Zero
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift Finset Harborth.Even47.Cube LinearMap Polynomial
noncomputable section
variable {a d j n : ℕ}
abbrev EvalCoef (a d j : ℕ) := Coeff (K a d) (U a d j) a d
abbrev LiftCoef (a d j : ℕ) := Box a d j → Fr (K a d)
def gridValue (v : U a d j × Fin n → K a d) (x : K a d) (r : A a) (q : A d) :=
  ∑ i : U a d j, ∑ b : Fin n, s r ^ i.1.val * u q ^ i.2.val * x ^ b.val * v (i,b)

def before (f : LiftCoef a d j) (t : T a d) (r : A a) (q : A d) :=
  ∑ i : U a d j, ∑ b : Fin (a+d),
    algebraMap (K a d) (Fr (K a d)) (s r) ^ i.1.val *
    algebraMap (K a d) (Fr (K a d)) (u q) ^ i.2.val *
    (Even47.extend a d (lam t)) ^ b.val * f (i.1,i.2,b)

variable {f : LiftCoef a d j} {v : EvalCoef a d j} {p : Coeff (K a d)[X] (U a d j) a d}
def Matches (f : LiftCoef a d j) (v : EvalCoef a d j) (p : Coeff (K a d)[X] (U a d j) a d) :=
  ∀ i b, inc (p (i,b)) = eps (K a d) ^ min b.val (a-1) * f (i.1,i.2,b) ∧
    (p (i,b)).coeff 0 = v (i,b)
set_option maxHeartbeats 1000000

theorem beforeA (ha : 0 < a) (h : Matches f v p) (t r : A a) (q : A d) :
    Red (before f (.inl t) r q) (gridValue (left v) (s t) r q) := by
  unfold before gridValue
  apply Red.sum
  intro i _
  let c := s (d:=d) r ^ i.1.val * u q ^ i.2.val
  have e :
      (∑ b : Fin a, c * s t ^ b.val * left v (i,b)) =
      ∑ b : Fin (a+d), c * s t ^ b.val *
        (if h : b.val < a then left v (i,⟨b.val,h⟩) else 0) := by
    rw [Fin.sum_univ_add]
    simp [Fin.val_castAdd,Fin.val_natAdd]
  rw [e]
  apply Red.sum
  intro b _
  have hb := (residual_powers b (f (i.1,i.2,b)) _ (h i b).1).1
  have hr := Red.poly (X^(b.val-(a-1))*p (i,b))
  rw [hb,← coeff_zero_eq_eval_zero,(residual_limits ha p v (fun z => (h z.1 z.2).2) i b).1] at hr
  have he := ((((Red.const (s (d:=d) r)).pow i.1.val).mul
    ((Red.const (u (a:=a) q)).pow i.2.val)).mul
    ((adjusted_red (a:=a) (d:=d) (.inl t)).pow b.val)).mul hr
  rw [transformA,mul_pow]
  convert he using 1
  · unfold eps; ring

  · rfl

def wide (v : EvalCoef a d j) (i q : A d) (r : A a) :=
  ∑ z : U a d j, ∑ b : Fin (a+d), s r ^ z.1.val * u q ^ z.2.val *
    u i ^ (a+d-1-b.val) * ((X^(a-1-b.val)*C (v (z,b))).coeff 0)

theorem beforeB (h : Matches f v p) (i q : A d) (r : A a) :
    Red (eps (K a d) ^ (a-1) * adjusted (.inr i)^(a+d-1) * before f (.inr i) r q)
      (wide v i q r) := by
  unfold wide before
  simp only [mul_sum]
  apply Red.sum
  intro z _
  apply Red.sum
  intro b _
  have hb := (residual_powers b (f (z.1,z.2,b)) _ (h z b).1).2
  have hr := Red.poly (X^(a-1-b.val)*p (z,b))
  rw [hb,← coeff_zero_eq_eval_zero,at_zero,(h z b).2] at hr
  have he := ((((Red.const (s (d:=d) r)).pow z.1.val).mul
    ((Red.const (u (a:=a) q)).pow z.2.val)).mul
    ((adjusted_red (a:=a) (d:=d) (.inr i)).pow (a+d-1-b.val))).mul hr
  rw [transformB,at_zero,coeff_C_zero]
  convert he using 1
  · have hn : adjusted (a:=a) (d:=d) (.inr i) ≠ 0 :=
      (adjusted_red _).ne_zero (u_ne _)
    rw [pow_sub₀ _ hn (show b.val ≤ a+d-1 by omega)]
    unfold eps; ring
  · rfl

theorem wide_eq (hv : v ∈ ker left) (i q : A d) (r : A a) :
    wide v i q r = gridValue (right v) (u i) r q := by
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_add]
  have ez (b : Fin a) : v (z,Fin.castAdd d b) = 0 :=
    congrFun (mem_ker.mp hv) (z,b)
  simp only [ez,map_zero,mul_zero,coeff_zero,sum_const_zero,zero_add]
  rw [← Equiv.sum_comp (Fin.revPerm (n:=d)) (fun b : Fin d => s r ^ z.1.val * u q ^ z.2.val *
    u i ^ b.val * right v (z,b))]
  apply sum_congr rfl
  intro b _
  simp only [Fin.val_natAdd,at_zero,show a-1-(a+b.val)=0 by omega,if_true,
    coeff_C_zero,Fin.revPerm_apply,Fin.val_rev]
  rw [show a+d-1-(a+b.val) = d-(b.val+1) by omega]
  have h : right v (z,b.rev) = v (z,Fin.natAdd a b) := by
    change v (z,⟨a+d-1-b.rev.val,_⟩) = _
    congr 2
    apply Fin.ext
    simp [Fin.val_rev]; omega
  rw [h]


variable {D : B1 a d}

theorem gridA_zero (ha : 0 < a) (h : Matches f v p)
    (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (r : A a) (q : A d) : gridValue (left v) (s r) r q = 0 := by
  apply (beforeA ha h r r q).eq_zero
  simp only [before,U,Fintype.sum_prod_type,transformA]
  rw [sum_comm]
  apply sum_eq_zero
  intro m _
  rw [← mul_zero (algebraMap (K a d) (Fr (K a d)) (u q) ^ m.val),← row_zero hf r m]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro b _
  unfold adjusted eps zeroShift; ring

theorem gridB_zero (h : Matches f v p)
    (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (hv : v ∈ ker left)
    (r : A a) (q : A d) : gridValue (right v) (u q) r q = 0 := by
  rw [← wide_eq hv]
  apply (beforeB h q q r).eq_zero
  apply mul_eq_zero_of_right
  simp only [before,U,Fintype.sum_prod_type,transformB]
  apply sum_eq_zero
  intro m _
  rw [← mul_zero (algebraMap (K a d) (Fr (K a d)) (s r) ^ m.val),← col_zero hf q m]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro b _
  unfold adjusted eps zeroShift; ring

#print axioms gridA_zero
#print axioms gridB_zero
#print axioms beforeB
end
end Harborth.Even47.Limits
