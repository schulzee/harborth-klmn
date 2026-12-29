import Even47RowRemainder
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Harborth.EvenStage.General

theorem poly_steps (a d l i m k : ℕ) :
    wSlot a d ^ i * (source a d l * rowPoly a d (m+i) k) +
    source a d (l+i) * rowPoly a d m k ∈ spanOf (rowLow (l+i) (l+k+i)) := by
  induction i generalizing m with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero,Nat.add_zero]
    have z (x : Slot a d) : x+x=0 := by funext b p t r;exact CharTwo.add_self_eq_zero _
    rw [Nat.add_zero m,z];exact Submodule.zero_mem _
  | succ i ih =>
    have z : source a d (l+i) * (wSlot a d * rowPoly a d (m+1) k +
        source a d 1 * rowPoly a d m k) ∈ spanOf (rowLow (l+i+1) (l+k+i+1)) := by
      rw [poly_slide,mul_smul_comm]
      apply Submodule.smul_mem
      rw [show source a d (l+i) * mono ⟨0,0,0,k+1⟩ = mono ⟨0,l+i,0,k+1⟩ by
        funext b p t r; simp [source,mono]]
      exact mon_mem _ ⟨rfl,rfl,by dsimp;omega,by dsimp;omega⟩
    have t := Submodule.add_mem _ (low_raise (ih (m+1))) z
    rw [mul_add,mul_add (source _ _ _),← add_assoc,add_assoc (_ * (_ ^ _ * _)),
      mul_left_comm (source a d (l+i)) (wSlot a d)] at t
    have cancel (x : Slot a d) : x+x=0 := by funext b p t r;exact CharTwo.add_self_eq_zero _
    rw [cancel,add_zero,← mul_assoc (source _ _ _),
      show source a d (l+i) * source a d 1 = source a d (l+i+1) by
        funext b p t r;simp [source,mono,pow_succ],
      ← mul_assoc (wSlot a d),← pow_succ',show m+1+i=m+i.succ by omega] at t
    exact t

#print axioms poly_steps
end
end Harborth.Even47.Ordered
