import ThreeOdd47Prepare
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

/-- The lift construction must choose a presentation for each vector of W.
The extra mixed equation at level zero holds across that whole family. -/
structure RawSpace (W : Submodule (K a b) (Poly a b)) where
  size : (a:ℤ)^2*b^2 + price G 0 ≤ Module.finrank (K a b) W
  finite : FiniteDimensional (K a b) W
  sys : W → System a b
  lift : ∀ f, Lift G (sys f)
  present : ∀ f, f.val = (sys f).direct
  mixed : ∀ f g, M G (wz * (sys f).A.r 0 * (sys g).B.r 0) = 0

def RawGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1, ∃ W, Nonempty (RawSpace G W)
end
end Harborth.ThreeOdd47.Slot
