import ThreeOdd47Swap

/-! R96 §11. Diagonal restriction and initial equations under axis exchange. -/
namespace Harborth.ThreeOdd47.Slot.Swap
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {T : System b a}

theorem poly_diag (f : Poly a b) : poly (diag f) = diag (poly f) := by
  induction f using Transfer.by_mono with
  | h i j s t =>
    rw [poly_mono]
    simp only [diag,mono,map_mul,map_pow,rename_X,poly_X]
    simp [perm]
    ac_rfl
  | z => simp [diag]
  | add _ _ i j => simp only [diag,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [diag,map_smul,poly_smul] at *; rw [i]

theorem startY (h : T.r 0 = poly (S.r 0)) (e : StartX (graph G) T) : StartY G S := by
  have j : T.J = poly S.J := by rw [System.J,System.J,h,map_add,poly_rev]
  intro u hu g hg k hk i hi
  apply (scalar (a:=a) (b:=b)).injective
  rw [← col_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono,← j,← h]
  exact e u hu g hg k hk i hi

#print axioms poly_diag
#print axioms startY
end
end Harborth.ThreeOdd47.Slot.Swap
