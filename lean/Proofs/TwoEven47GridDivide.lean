import TwoEven47GridResidues
import TwoEven47GridBasis
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path
def xi (a d : ℕ) : Slot a d := fun _ p _ r => s p + s r

def quot (a d y : ℕ) : ℕ → ℕ → Slot a d
  | 0, _ => 0
  | x+1, t => if t < a then mono ⟨y,x,0,t⟩ + quot a d y x (t+1) else 0

theorem quot_box {x y t : ℕ} (hx : x < a-j) (hy : y < d-j) :
    quot a d y x t ∈ spanOf (fun e => e.s+j+2 ≤ a ∧ e.u+j < d ∧ e.y < a ∧ e.v = 0) := by
  induction x generalizing t with
  | zero => rw [quot]; exact Submodule.zero_mem _
  | succ x ih =>
    rw [quot]
    split
    · exact Submodule.add_mem _ (mon_mem _ (by simp;omega)) (ih (by omega))
    exact Submodule.zero_mem _

def normal (a y n : ℕ) : Powers := ⟨y,n-a,0,min n a⟩

theorem quot_eq (x y t : ℕ) (ht : t ≤ a) :
    xi a d * quot a d y x t + mono (normal a y (x+t)) = mono ⟨y,x,0,t⟩ := by
  induction x generalizing t with
  | zero => simp [quot,normal,Nat.sub_eq_zero_of_le ht,min_eq_left ht]
  | succ x ih =>
    by_cases h : t < a
    · rw [quot,if_pos h,mul_add,add_assoc,show x+1+t = x+(t+1) by omega,ih _ h]
      funext i p q r
      simp only [Pi.add_apply,Pi.mul_apply,xi,mono,pow_succ]
      ring_nf
      simp [CharTwo.two_eq_zero]
    · have e : t = a := by omega
      subst t
      simp [quot,normal]

def rest (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun J i p q r := ∑ n : A a,
    (∑ b : A a, recover (s (d:=d)) n.val b * J i b q b) *
      (s p ^ (n.val-a) * s r ^ min n.val a)
  map_add' := by intros; funext i p q r; simp [mul_add,sum_add_distrib,add_mul]
  map_smul' := by intros; funext i p q r; simp [mul_left_comm,← mul_sum,mul_assoc]

theorem rest_mono (y x t : ℕ) (h : x+t < 2*a) :
    rest a d (mono ⟨y,x,0,t⟩) = mono (normal a y (x+t)) := by
  funext i p q r
  have b (n : A a) :
      ∑ z : A a, recover (s (d:=d)) n.val z * mono ⟨y,x,0,t⟩ i z q z =
        u i ^ y * (if n.val = x+t then 1 else 0) := by
    rw [← recover_power s_injective n.val h,mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [mono,pow_add];ring
  simp only [rest,LinearMap.coe_mk,AddHom.coe_mk,b]
  rw [sum_eq_single_of_mem (⟨x+t,h⟩ : A a) (mem_univ _)]
  · simp [mono,normal,mul_assoc]
  intro n _ ne
  simp [show n.val ≠ x+t from fun e => ne (Fin.ext e)]

#print axioms quot_eq
#print axioms rest_mono
end
end Harborth.TwoEven47.Special
