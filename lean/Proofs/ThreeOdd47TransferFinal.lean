import ThreeOdd47TransferAssemble
import ThreeOdd47TransferMask
import ThreeOdd47TransferDirect
import ThreeOdd47TransferPeak
import ThreeOdd47DeficitFinal

/-! R96 §§9–10. Reduction of the full transfer to §8 alone. -/
namespace Harborth.ThreeOdd47.Slot.Transfer

theorem of_first (h : First.Goal) : TransferGoal :=
  transfer h mask direct Deficit.sum_goal reflected

#print axioms of_first
end Harborth.ThreeOdd47.Slot.Transfer
