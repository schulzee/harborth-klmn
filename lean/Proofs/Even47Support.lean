import Even47Table

/-! D7.5 and D8.1 in monomial coordinates (u,s;v,Y). All subtractions
in degree caps are moved to the left so negative caps have empty support. -/
namespace Harborth.Even47.Support

inductive Piece where
  | box
  | colL (c : ℕ)
  | colR (c : ℕ)
  | rowL (c : ℕ)
  | rowR (c : ℕ)
  deriving DecidableEq

variable {a d u s v y : ℕ} {i j : Piece}

def allowed (a d u s v y : ℕ) : Piece → Prop
  | .box => u+2 ≤ d ∧ s+2 ≤ a ∧ v+2 ≤ d ∧ y+2 ≤ a
  | .colL c => 1 ≤ c ∧ c < a ∧ c < d ∧ u+1 = d+c ∧ s+5 ≤ a ∧ v+c+5 ≤ d ∧ y+c+5 ≤ a
  | .colR c => 1 ≤ c ∧ c < a ∧ c < d ∧ v+1 = d+c ∧ y+5 ≤ a ∧ u+c+5 ≤ d ∧ s+c+5 ≤ a
  | .rowL c => 1 ≤ c ∧ c < a ∧ c < d ∧ s+1 = a+c ∧ u+5 ≤ d ∧ v+c+5 ≤ d ∧ y+c+5 ≤ a
  | .rowR c => 1 ≤ c ∧ c < a ∧ c < d ∧ y+1 = a+c ∧ v+5 ≤ d ∧ u+c+5 ≤ d ∧ s+c+5 ≤ a

theorem unique_piece (hi : allowed a d u s v y i) (hj : allowed a d u s v y j) : i = j := by
  cases i <;> cases j <;> simp only [allowed] at hi hj <;> first | rfl | omega | (congr 1; omega)

theorem bounds (h : allowed a d u s v y i) :
    u+v+3 ≤ 2*d ∧ s+y+3 ≤ 2*a ∧ u+y+3 ≤ a+d ∧ s+v+3 ≤ a+d ∧
    u+2 ≤ d+min a d ∧ v+2 ≤ d+min a d ∧ s+2 ≤ a+min a d ∧ y+2 ≤ a+min a d := by
  cases i <;> simp only [allowed] at h <;> omega

/-- Explicit facts used to select a monomial in Lemma 9.14. -/
theorem columns (h : allowed a d u s v y i) :
    u ≠ d-1 ∧ v ≠ d-1 ∧
    (d-1 ≤ u → ∃ c, i = .colL c ∧ 1 ≤ c ∧ u+1 = d+c) ∧
    (d-1 ≤ v → ∃ c, i = .colR c ∧ 1 ≤ c ∧ v+1 = d+c) := by
  cases i <;> simp [allowed] at h ⊢ <;> omega

theorem cyclic_slot (h : allowed a d u s v y i) :
    (u+2 ≤ 2*d ∧ s+2 ≤ 2*a) ∨ (v+2 ≤ 2*d ∧ y+2 ≤ 2*a) := by
  have := bounds h
  omega

#print axioms unique_piece
#print axioms bounds
#print axioms columns
#print axioms cyclic_slot
end Harborth.Even47.Support
