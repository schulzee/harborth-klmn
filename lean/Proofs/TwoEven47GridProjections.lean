import TwoEven47GridP
import TwoEven47GridSwap
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.TwoEven47.Grid
def powT (a d : ℕ) : Slot a d := fun _ _ t _ => u t ^ (d-1)
def X (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  (LinearMap.mul _ _ (powT a d)).comp (P a d j)

def yp (i : Box a d j) : Powers :=
  ⟨i.2.1.val,i.1.val,a+d-1-i.2.2.val,a-1⟩
def Y (a d j : ℕ) : Small a d j →ₗ[K a d] Slot a d :=
  ∑ i : Box a d j, (LinearMap.proj i).smulRight
    (if a < i.2.2.val then mono (yp i) else 0)

theorem X_box (v : Small a d j) (hd : 0 < d) : X a d j v ∈ ASpace a d := by
  have h := p_mem v
  change powT a d * P a d j v ∈ _
  generalize P a d j v = f at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold pbox at he
    have eq : powT a d * mono e = mono ⟨e.u,e.s,d-1,e.y⟩ := by
      funext i p q r
      simp only [powT,Pi.mul_apply,mono,he.2.2.2,pow_zero]; ring
    rw [eq]; apply mon_mem; simp only [fringeA]; omega
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
  | smul c _ _ t => rw [mul_smul_comm]; exact Submodule.smul_mem _ c t

theorem Y_box (v : Small a d j) : Y a d j v ∈ GSpace a d := by
  rw [Y,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smulRight_apply]
  apply Submodule.smul_mem
  split
  · refine ⟨mono (high (yp i)),mon_mem _ ?_,?_⟩
    · have := i.1.isLt; simp only [fringeB,high,yp]; omega
    rw [hi_mono]; rfl
  exact Submodule.zero_mem _

#print axioms X_box
#print axioms Y_box
end
end Harborth.TwoEven47.Special
