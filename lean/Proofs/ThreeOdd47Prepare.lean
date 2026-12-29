import ThreeOdd47Systems

/-! R96 §§8–12. Both forms of (S) live over the original field. -/
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def col : Kernel a b := fun p q =>
  if p.2 = q.2 ∧ p.1 ≠ q.1 then rect G p q else 0
def row : Kernel a b := fun p q =>
  if p.1 = q.1 ∧ p.2 ≠ q.2 then rect G p q else 0

def StartX (S : System a b) : Prop := ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ j ≤ b,
  fold (col G) (S.J * mono g (h+j) e 0) =
    M G ((mono e j g h + mono g j e h) * S.r 0)

def StartY (S : System a b) : Prop := ∀ e ≤ b, ∀ g ≤ b, ∀ h ≤ a, ∀ j ≤ a,
  fold (row G) (S.J * mono (h+j) g 0 e) =
    M G ((mono j e h g + mono j g h e) * S.r 0)

structure Prepared (S : System a b) : Prop where
  kind : Lift G S ∨ Central G S
  vanish : ordered G S.J = 0
  startX : StartX G S
  startY : StartY G S

def SpaceGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  ∃ W, Space G W

def TransferGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  ∀ S : System a b, Prepared G S → Entry (Next G) S.J

def StartGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  (∀ W, Space G W → ∀ f ∈ W, ordered G f = 0 →
    (∃ S, Prepared G S ∧ f + rev f = S.J) ∧
    (rev f = f → ∃ S, Prepared G S ∧ f = S.J)) ∧
  (∀ f, Next G f → ordered G f = 0 → ∃ S, Prepared G S ∧ f = S.J)

end
end Harborth.ThreeOdd47.Slot
