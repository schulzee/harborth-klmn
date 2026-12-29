import TripArc
namespace Harborth.TripArc

/-- Values attained by continuous good drawings. -/
def Good (l m n w : ℕ) : Prop := ∃ P : Drawing l m n, count P = w

end Harborth.TripArc
