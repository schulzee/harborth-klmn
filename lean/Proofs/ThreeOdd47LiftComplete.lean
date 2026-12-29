import ThreeOdd47LiftBuild
import ThreeOdd47CorrectionDivide
import ThreeOdd47CorrectionFinal
import ThreeOdd47TaggedPos
import ThreeOdd47Tagged
import ThreeOdd47ZeroComplete

/-! R96 §§5–7. The normalized regular solutions, their numerator lifts, and
the exceptional kernel together give all the required dimensions and mixed equations. -/
namespace Harborth.ThreeOdd47.Slot
open Lim

theorem rawGoal : RawGoal := by
  intro a b ha hb G
  obtain ⟨F⟩ := posFamilies G ha hb (buildA G ha (divideA ha hb)) (buildB G hb (divideB ha hb))
  obtain ⟨A,B,z⟩ := level_zero G
  exact tagged F z (fun s t => gen_lift z ha hb s t)

#print axioms rawGoal
end Harborth.ThreeOdd47.Slot
