import Even47StageEnd
import Even47RestartDiag
import Even47RestartPath
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {Q : Slot a d} {B : Sequence a d}

theorem restart_R_zero (g : Shape (i+1) Q) (sym : rev Q = Q)
    (eq : J = wSlot a d * Q) (ini : Initial D J B) (z : ∀ r b t, B 0 r b t = 0)
    {p h b : ℕ} (hp : p < d) (hh : h < a) (hb : b ≤ 1) :
    R D (restartTest Q p h b) = 0 := by
  rw [restart_split D g hp hh hb,← map_add]
  have e : rev (restartTest Q p h b) =
      rev (zSlot a d) * Q * rev (mono ⟨p,h+b,p,h⟩) := by
    conv_rhs => arg 1; arg 2; rw [← sym]
    rfl
  rw [e]
  interval_cases b
  · have symm : rev (zSlot a d) * Q * rev (mono ⟨p,h+0,p,h⟩) = restartTest Q p h 0 := by
      funext j l q r; simp only [restartTest,rev,zSlot,mono,Pi.mul_apply,Nat.add_zero];ring
    rw [symm,map_add,CharTwo.add_self_eq_zero]
  · have t := ini (p+1) p h h hp hp hh.le hh.le (by omega)
    simp only [Compare.Z,Compare.row,z,mul_zero,sum_const_zero] at t
    refine Eq.trans (congrArg (H D) ?_) t.symm
    rw [eq]
    funext j l q r
    simp only [restartTest,rev,wSlot,zSlot,mono,Pi.mul_apply,Pi.add_apply,pow_succ]; ring

theorem restart_alt (dd : 2 ≤ d) (g : Shape (i+1) Q) (sym : rev Q = Q)
    (v : Vanish D Q) (eq : J = wSlot a d * Q)
    (ini : Initial D J B) (z : ∀ r b t, B 0 r b t = 0) : AltRows Q := by
  apply restart_diag (D:=D) (by omega)
  · refine Submodule.span_le.mpr ?_ g.box
    rintro _ ⟨e,he,rfl⟩
    exact mon_mem e he.1
  · intro r j t
    exact congrFun (congrFun (congrFun (congrFun sym t) r) j) r
  · change NoDiag D (zRows Q) 0
    apply diag_of_moments
    intro p hp n hn
    have en : n = n/2 + n%2 + n/2 := by omega
    rw [en,restart_R v]
    exact restart_R_zero g sym eq ini z hp (by omega) (by omega)

#print axioms restart_alt
end
end Harborth.Even47.Ordered
