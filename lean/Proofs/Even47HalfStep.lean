import Even47Assembly
import Even47KeysNext
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

theorem Ready.prev_tests (dd : 0 < d) (g : Ready D ha (i+1) J) :
    HorizontalTests D (wSlot a d * J) := by
  obtain ⟨U,tw,pr,z⟩ := g.history.resolve_left (by omega)
  apply horizontal_stage ha dd g.shape rfl tw _ pr z
  constructor
  · intro r b t; simp [wSlot,CharTwo.add_self_eq_zero]
  · intro r b; exact z b r b

theorem half_step (dd : 0 < d) : HalfStep D ha := by
  intro i J g
  have h := g.original
  rw [pow_succ,mul_assoc] at h
  exact next_half g.shape h rfl (g.prev_tests dd) g.sym g.alt

theorem grid_of_square (sq : OnLarge @SquareStep) : OneGrid :=
  grid_of_steps (fun _ dd _ _ _ => half_step (by omega)) sq

theorem paper_of_square (sq : OnLarge @SquareStep) (g : Parity.GridBridge) :
    OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  ⟨grid_of_square sq,Fan.both g (grid_of_square sq)⟩

#print axioms half_step
#print axioms grid_of_square
#print axioms paper_of_square
end
end Harborth.Even47.Ordered
