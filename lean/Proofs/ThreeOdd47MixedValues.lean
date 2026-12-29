import ThreeOdd47Lift
import ThreeOdd47MomentHub

namespace Harborth.ThreeOdd47.Mixed
open Finset Matrix Harborth.BasePaper.Pencil
open Harborth.Even47 (F weight)
noncomputable section
variable {a h n l m L M j : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (B : B1 a h n) (b : Fin n)

abbrev Coef (l m a h : ℕ) (Z : Type) := Box l m (a+h+1) → Z

def value (f : Coef l m a h Z) (p : O a) (q : O h) (r : T a h) :=
  ∑ i, f i * (φ (x p) ^ i.1.val) * (φ (y q) ^ i.2.1.val) * (φ (lam r) ^ i.2.2.val)

theorem vanA {f : Coef l m a h Z}
    (hf : f ∈ LinearMap.ker ((zeroA a h l m).map φ).mulVecLin) (p : O a) (q : O h) :
    value φ f p q (.inl p) = 0 := by
  let U := ((zeroA a h l m).map φ).mulVecLin f
  have hU : U = 0 := hf
  have e : value φ f p q (.inl p) =
      ∑ r : Fin m, (φ (y q)) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,Matrix.map_apply,
      apply_ite φ,map_zero,map_mul,map_pow,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

theorem vanB {f : Coef l m a h Z}
    (hf : f ∈ LinearMap.ker ((zeroB a h l m).map φ).mulVecLin) (p : O a) (q : O h) :
    value φ f p q (.inr q) = 0 := by
  let U := ((zeroB a h l m).map φ).mulVecLin f
  have hU : U = 0 := hf
  have e : value φ f p q (.inr q) =
      ∑ r : Fin l, (φ (x p)) ^ r.val * U (q,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,Matrix.map_apply,
      apply_ite φ,map_zero,map_mul,map_pow,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

def term (f : Coef l m a h Z) (p : O a) (q : O h) (r : T a h) :=
  φ (weight (x (h:=h)) p * weight (y (a:=a)) q * weight lam r * mask B b p q r) *
    value φ f p q r

theorem eval_moments (f : Coef l m a h Z) (g : Box L M (a+h+1)) :
    ((test B b l m L M).map φ).mulVecLin f g =
    ∑ p : O a, ∑ q : O h, ∑ r : T a h, term φ B b f p q r *
      φ (x p) ^ g.1.val * φ (y q) ^ g.2.1.val * φ (lam r) ^ g.2.2.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,test,of_apply,Matrix.map_apply,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [term,value,mul_sum,sum_mul,map_mul,map_pow,pow_add]
  apply sum_congr rfl
  intro i _
  ring

def supported (l m : ℕ) : Submodule Z (Coef l m a h Z) where
  carrier := { f | ∀ p q r, r ≠ .inl p → r ≠ .inr q → B.bit (.inl (p,q)) (starC b r) = 1 →
    value φ f p q r = 0 }
  zero_mem' := by intros p q r _ _ _; simp [value]
  add_mem' := by
    intro f g hf hg p q r e d z
    simpa only [value,Pi.add_apply,add_mul,sum_add_distrib,add_zero] using
      congrArg₂ (· + ·) (hf p q r e d z) (hg p q r e d z)
  smul_mem' := by
    intro c f hf p q r e d z
    simpa only [value,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc,mul_zero] using
      congrArg (c * ·) (hf p q r e d z)

theorem off {f : Coef l m a h Z} (hf : f ∈ supported φ B b l m)
    (p : O a) (q : O h) (r : T a h) (e : r ≠ .inl p) (g : r ≠ .inr q) :
    term φ B b f p q r = 0 := by
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (B.bit (.inl (p,q)) (starC b r)) with hz|hz
  · simp [term,mask,hz]
  simp [term,hf p q r e g hz]

#print axioms eval_moments
#print axioms vanA
#print axioms vanB
end
end Harborth.ThreeOdd47.Mixed
