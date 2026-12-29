import TwoEven47GridDivide
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path

def P (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  ∑ i : Box a d j, (LinearMap.proj i).smulRight
    (if i.2.2.val ≤ a then quot a d i.2.1.val i.1.val i.2.2.val else 0)

def pbox (a d j : ℕ) (e : Powers) :=
  e.s+j+2 ≤ a ∧ e.u+j < d ∧ e.y < a ∧ e.v = 0

theorem p_mem (v : Small a d j) : P a d j v ∈ spanOf (pbox a d j) := by
  rw [P,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smulRight_apply]
  apply Submodule.smul_mem
  split
  · exact quot_box i.1.isLt i.2.1.isLt
  exact Submodule.zero_mem _

theorem p_eq (v : Small a d j) :
    xi a d * P a d j v + rest a d (lead v) = lead v := by
  unfold lead
  rw [P,LinearMap.sum_apply,mul_sum,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smulRight_apply,LinearMap.proj_apply]
  by_cases h : i.2.2.val ≤ a
  · rw [if_pos h,if_pos h,mul_smul_comm,map_smul,← smul_add,rest_mono _ _ _ (by omega),quot_eq _ _ _ h]
  simp [h]

theorem divided {D : B1 a d} {v : Small a d j} (hv : v ∈ limA D j) :
    xi a d * P a d j v = lead v := by
  obtain ⟨f,hf,h⟩ := representative D hv
  have z (i : A d) (p : A a) (q : A d) : lead v i p q p = 0 :=
    (lead_eval h p p i q).eq_zero (vanish hf.1 p i)
  have e : rest a d (lead v) = 0 := by
    funext i p q r
    simp [rest,z]
  simpa only [e,add_zero] using p_eq v

#print axioms p_mem
#print axioms divided
end
end Harborth.TwoEven47.Special
