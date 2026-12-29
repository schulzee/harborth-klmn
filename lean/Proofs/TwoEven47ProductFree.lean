import TwoEven47ProductBoth
import TwoEven47RecoverLift
import TwoEven47Central
import TwoEven47MixExtend
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Even47.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

open Grid
def trimmed (a d : ℕ) (e : Powers) := e.y+2 ≤ a ∧ e.v+2 ≤ d

theorem rev_trim {P : ℕ → Powers → Prop} (hz : ∀ i, i ≤ j → z i ∈ spanOf (P i))
    (low : ∀ i, i ≤ j → ∀ g, P i g → g.s+2 ≤ a ∧ g.u+2 ≤ d) :
    rev (tail j 0 z) ∈ spanOf (trimmed a d) := by
  change flipMap a d (tail j 0 z) ∈ _
  simp only [tail,Nat.sub_zero,zero_add,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have h : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have e := hz i h
  generalize z i = E at e ⊢
  induction e using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [V_power]
    change rev (mono _) ∈ _
    rw [rev_mono]
    exact mon_mem _ (low i h g hg)
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add,map_add];exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [mul_smul_comm,map_smul];exact Submodule.smul_mem _ _ x

theorem center_trim {L : Slot a d} (hl : L ∈ center D) :
    L ∈ spanOf (fun g => g.y < a ∧ g.v < d) ∧
    rev L ∈ spanOf (fun g => g.y < a ∧ g.v < d) := by
  have h := center_band D hl
  constructor
  · exact lift_span (by simp only [band]; intros;omega) h
  · apply rev_span
    exact lift_span (by simp only [band,Powers.flip]; intros;omega) h

theorem lift_sum (F : Full D) (x : Tails D) :
    F.toLiftFamily.lift x =
      ∑ j : Level a d, (tail j.val 0 (fun i => F.eA j i (x j).1) +
        rev (tail j.val 0 (fun i => F.eB j i (x j).2))) := by
  rw [LiftFamily.lift_apply]
  apply sum_congr rfl
  intro j _
  simp only [tail,Nat.sub_zero,zero_add,sum_add_distrib]
  exact congrArg (_ + ·) (map_sum (flipMap a d) _ _).symm

end
end Harborth.TwoEven47.Positive
