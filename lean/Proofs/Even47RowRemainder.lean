import Even47KeysRows
import Even47Bands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Harborth.EvenStage.General

def rowPoly (a d m k : ℕ) : Slot a d := fun _ p _ r => polyPart m k (s p) (s r)
def source (a d n : ℕ) : Slot a d := mono ⟨0,n,0,0⟩

theorem poly_slide (m k : ℕ) :
    wSlot a d * rowPoly a d (m+1) k + source a d 1 * rowPoly a d m k =
    series (K a d) (m+1) k • mono ⟨0,0,0,k+1⟩ := by
  funext b p t r
  have e := part_split m k (s (d:=d) p) (s r)
  rw [part_succ,part_diag] at e
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,wSlot,rowPoly,source,
    mono,pow_zero,pow_one,one_mul,mul_one]
  apply CharTwo.add_eq_zero.mp
  rw [series_succ,add_mul (series _ _ _)] at e
  rw [← add_assoc] at e
  have t := add_right_cancel e
  rw [add_assoc,t,add_assoc,CharTwo.add_self_eq_zero,add_zero,CharTwo.add_self_eq_zero]

def rowLow (a n : ℕ) (e : Powers) :=
  e.u = 0 ∧ e.v = 0 ∧ e.s < a ∧ e.s + e.y = n

theorem low_raise {n l : ℕ} (h : J ∈ spanOf (rowLow l n)) :
    wSlot a d * J ∈ spanOf (rowLow (l+1) (n+1)) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    have eq : wSlot a d * mono e =
        mono ⟨e.u,e.s+1,e.v,e.y⟩ + mono ⟨e.u,e.s,e.v,e.y+1⟩ := by
      funext j l q r
      simp only [wSlot,mono,Pi.mul_apply,Pi.add_apply,pow_succ]; ring
    rw [eq]
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [rowLow] at * <;> omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

#print axioms poly_slide
end
end Harborth.Even47.Ordered
