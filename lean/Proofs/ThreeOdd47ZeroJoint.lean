import ThreeOdd47ZeroDim
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
open MvPolynomial
open Harborth.EvenStage.OrderOne.Shift

def leadL (a b : ℕ) : Vec0 a b →ₗ[K a b] Poly a b where
  toFun := lead0
  map_add' := by
    intros
    simp only [lead0,Pi.add_apply,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intros; split <;> simp
  map_smul' := by
    intros
    simp only [lead0,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
    apply sum_congr rfl; intros; split <;> simp [mul_smul]

theorem lead_coeff {f : Vec0 a b} (hf : lead0 f = 0) (i : Box a (b+1) (a+b+1))
    (hi : i.2.2.val ≤ b) : f i = 0 := by
  let r : Box a (b+1) (a+b+1) → Fin 4 →₀ ℕ :=
    fun p => expo p.1 p.2.1 0 p.2.2
  have inj : Function.Injective r := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ h
    have hx := DFunLike.congr_fun h 0
    have hy := DFunLike.congr_fun h 1
    have hz := DFunLike.congr_fun h 3
    simp [r,expo] at hx hy hz
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext (by change w.val = z.val; omega)))
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq := Fintype.linearIndependent_iff.mp li
    (fun j => if j.2.2.val ≤ b then f j else 0) (by
      simpa only [lead0,mono_eq,Function.comp_apply,coe_basisMonomials,r,ite_smul,zero_smul] using hf) i
  simpa only [if_pos hi] using eq

def wideL (a b : ℕ) : Vec0 a b →ₗ[K a b] Poly a b where
  toFun := wide0
  map_add' := by
    intros
    simp only [wide0,Pi.add_apply,add_smul,← sum_add_distrib]
    apply sum_congr rfl; intros; split <;> simp
  map_smul' := by
    intros
    simp only [wide0,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]
    apply sum_congr rfl; intros; split <;> simp [mul_smul]

theorem wide_coeff {f : Vec0 a b} (hf : wide0 f = 0) (i : Box a (b+1) (a+b+1))
    (hi : b ≤ i.2.2.val) : f i = 0 := by
  let r : Box a (b+1) (a+b+1) → Fin 4 →₀ ℕ :=
    fun p => expo p.1 p.2.1 (a+b-p.2.2.val) 0
  have inj : Function.Injective r := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ h
    have hx := DFunLike.congr_fun h 0
    have hy := DFunLike.congr_fun h 1
    have hz := DFunLike.congr_fun h 2
    simp [r,expo] at hx hy hz
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext (by change w.val = z.val; omega)))
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq := Fintype.linearIndependent_iff.mp li
    (fun j => if b ≤ j.2.2.val then f j else 0) (by
      simpa only [wide0,mono_eq,Function.comp_apply,coe_basisMonomials,r,ite_smul,zero_smul] using hf) i
  simpa only [if_pos hi] using eq

theorem joint {f : Vec0 a b} (h : lead0 f = 0) (k : wide0 f = 0) : f = 0 := by
  funext i
  exact (le_total i.2.2.val b).elim (lead_coeff h i) (wide_coeff k i)
#print axioms joint
end
end Harborth.ThreeOdd47.Slot.Lim
