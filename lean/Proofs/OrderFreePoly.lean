import OrderFreeOrth
import OrderBasisKey

/-! The symmetric alternating coefficient space in §1. A coordinate
indexes exactly one two-term orbit. We keep exponents paired as (u,s). -/
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] {N M n : ℕ}

abbrev Coeff (K : Type) (n : ℕ) := ↥(support n) → K

def term (u : Fin N → K) (s : Fin M → K) (x y : Slot) : Arr K N M :=
  fun i j => u i.1 ^ x.1 * s i.2 ^ x.2 * u j.1 ^ y.1 * s j.2 ^ y.2

def eval (u : Fin N → K) (s : Fin M → K) : Coeff K n →ₗ[K] Arr K N M where
  toFun := fun c => ∑ t : ↥(support n), c t •
    (term u s t.val.1 t.val.2 + term u s t.val.2 t.val.1)
  map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

theorem eval_symm (u : Fin N → K) (s : Fin M → K) (c : Coeff K n) (e f : Grid N M) :
    eval u s c e f = eval u s c f e := by
  simp only [eval,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,term]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem eval_diag [CharP K 2] (u : Fin N → K) (s : Fin M → K) (c : Coeff K n) (e : Grid N M) :
    eval u s c e e = 0 := by
  simp only [eval,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,term]
  refine sum_eq_zero fun t _ => ?_
  rw [show u e.1 ^ t.val.1.1 * s e.2 ^ t.val.1.2 * u e.1 ^ t.val.2.1 * s e.2 ^ t.val.2.2 =
     u e.1 ^ t.val.2.1 * s e.2 ^ t.val.2.2 * u e.1 ^ t.val.1.1 * s e.2 ^ t.val.1.2 by ring,
    CharTwo.add_self_eq_zero,mul_zero]

end
end Harborth.OrderFree
