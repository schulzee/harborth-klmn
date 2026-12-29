import TwoEven47GridCumul
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem extended (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    {z : ℕ → Slot a d} (A : ReadyA D j z) (he : A.e = raw P) : extendA A := by
  have ex (n : ℕ) : ∃ C ∈ spanOf (narrow a d),
      (∀ p q t, C q p t p = correction P (j+n) q p t p) ∧ (n=0 → C = correction P j) := by
    by_cases h : n = 0
    · subst n; exact ⟨_,narrow_mem P le_rfl,by simp⟩
    obtain ⟨C,hC,eq⟩ := replace_corr P (j+n)
    exact ⟨C,hC,eq,by simp [h]⟩
  choose C hc h using ex
  let U := fun n => conv (numerator P) (j+n) + C n
  have diag (n p q t) : U n q p t p = 0 := by
    simp only [U,Pi.add_apply,conv_diag hf hn,(h n).1,CharTwo.add_self_eq_zero]
  refine ⟨U,?_,fun n L hL hd => free_corr hf hn hj _ (hc n) hL hd,?_,?_⟩
  · rw [he,tail_eq P (Nat.zero_le _),Nat.sub_zero,← num_correct hf hn j le_rfl]
    simp only [U,Nat.add_zero,(h 0).2 rfl]
  · intro n
    unfold U
    rw [← Nat.add_assoc,conv_succ,mul_add,← add_assoc,add_right_comm _ (C (n+1)),
        add_assoc (coeffs _ _) (V a d * conv _ _) (V a d * conv _ _),twice,add_zero]
    exact Submodule.add_mem _ (Submodule.add_mem _ (coeff_mem P _) (Grid.lift_span (P:=narrow a d) (Q:=boxB a d 1) (by simp only [narrow,boxB];intros;omega) (hc _))) (narrow_step (hc _))
  · intro n p q t
    simp only [Pi.add_apply,Pi.mul_apply,diag,mul_zero,add_zero]

#print axioms extended
end
end Harborth.TwoEven47.Positive
