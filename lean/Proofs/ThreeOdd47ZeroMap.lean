import ThreeOdd47ZeroJoint
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

open LinearMap

def quotient (f : limB G 0) (H : ZeroTests G) := (divide_lead G H f f.property).choose
variable (H : ZeroTests G)
theorem qsmall (f : limB G 0) : quotient G f H ∈ smallB a b :=
  (divide_lead G H f f.property).choose_spec.1
theorem qeq (f : limB G 0) : leadL a b f.val = eta * quotient G f H :=
  (divide_lead G H f f.property).choose_spec.2

theorem eta_ne : (eta : Poly a b) ≠ 0 := by
  simp only [eta,ne_eq,CharTwo.add_eq_zero,MvPolynomial.X_inj]
  decide

def Qmap : limB G 0 →ₗ[K a b] Poly a b where
  toFun f := quotient G f H
  map_add' := by
    intro x y
    apply mul_left_cancel₀ eta_ne
    rw [mul_add,← qeq,← qeq,← qeq,Submodule.coe_add,map_add]
  map_smul' := by
    intro c f
    apply mul_left_cancel₀ eta_ne
    rw [RingHom.id_apply,mul_smul_comm,← qeq,← qeq,Submodule.coe_smul_of_tower,map_smul]

def pairA : smallA a b →ₗ[K a b] Dual (K a b) (broad a b) :=
  LinearMap.mk₂ _ (fun Q R => cutA G (xi * R.val * Q.val))
    (by intros; rw [Submodule.coe_add,mul_add,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,mul_smul_comm,map_smul])
    (by intros; rw [Submodule.coe_add,mul_add,add_mul,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,mul_smul_comm,smul_mul_assoc,map_smul])

theorem zero_wide (f : ker (Qmap G H)) : wide0 f.val.val ∈ broad a b := by
  have z : lead0 f.val.val = eta * 0 := by
    exact (qeq G H f.val).trans (congrArg (eta * ·) (mem_ker.mp f.property))
  simpa [broad] using wide_trim _ 0 (Submodule.zero_mem (smallB a b)) z

def kernelMap : ker (Qmap G H) →ₗ[K a b] broad a b :=
  (((wideL a b).domRestrict (limB G 0)).domRestrict (ker (Qmap G H))).codRestrict _
    (zero_wide G H)

theorem kernel_inj : Function.Injective (kernelMap G H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply Subtype.ext
  apply Subtype.ext
  apply joint
  · exact (qeq G H f.val).trans ((congrArg (eta * ·) (mem_ker.mp f.property)).trans (mul_zero _))
  · exact congrArg Subtype.val h

#print axioms kernel_inj
end
end Harborth.ThreeOdd47.Slot.Lim
