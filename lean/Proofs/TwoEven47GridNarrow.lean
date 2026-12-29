import TwoEven47GridReplace
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem narrow_mem (P : Coeff a d j) {m : ℕ} (hm : m ≤ j) :
    correction P m ∈ spanOf (narrow a d) := by
  unfold correction
  have h := second_mem P m
  generalize second P m = S at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold shiftBox at he
    have e' : xp a d * mono e = mono ⟨e.u,e.s+1,e.v,e.y⟩ := by
      funext q p t r; simp only [Pi.mul_apply,xp,mono,pow_succ]; ring
    rw [e'];apply mon_mem; simp only [narrow];omega
  | zero => simp
  | add f g _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul c f _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

theorem narrow_step {L : Slot a d} (h : L ∈ spanOf (narrow a d)) :
    V a d * L ∈ spanOf (boxB a d 1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold narrow at he
    have e' : V a d * mono e = mono ⟨e.u,e.s,e.v+1,e.y+1⟩ := by
      funext q p t r; simp only [Pi.mul_apply,V,mono,pow_succ]; ring
    rw [e'];apply mon_mem; simp only [boxB];omega
  | zero => simp
  | add f g _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul c f _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

theorem coeff_mem (P : Coeff a d j) (m : ℕ) :
    coeffs (numerator P) m ∈ spanOf (boxB a d 1) := by
  have e : coeffs (numerator P) m = ∑ i, (P i).coeff m • mono (sh i) := by
    funext q p t r
    simp only [coeffs,numerator,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e];apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem;apply mon_mem
  have := i.2.1.isLt
  simp only [boxB,sh];omega

#print axioms coeff_mem
end
end Harborth.TwoEven47.Positive
