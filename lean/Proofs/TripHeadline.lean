import TripSeven

/-! The fixed-part headline results. The same placement attains both minima,
and the straight-line comparison needs only Valid, even for competitors
whose independent intersections need not be in general position. -/
namespace Harborth.TripArc.Headline
open Harborth.MainConjecture Harborth.Upper
noncomputable section
variable {l m n : ℕ}

def Optimal (l m n : ℕ) : Prop :=
  cr l m n = H l m n ∧ rectilinear l m n = H l m n ∧
  (∀ D : Drawing l m n, H l m n ≤ count D) ∧
  (∀ g : Place l m n, Valid g → H l m n ≤ crossings g) ∧
  ∃ (g : Place l m n) (v : Valid g) (j : General g)
    (x : Function.Injective fun i => (g i).1),
    crossings g = H l m n ∧ count (affineDrawing v j x) = H l m n

theorem optimal_of_exact (h : cr l m n = H l m n) : Optimal l m n := by
  have lower (D : Drawing l m n) := h.ge.trans (cr_le_count D)
  refine ⟨h, le_antisymm (rectilinear_le ..) (h.ge.trans (cr_le_rectilinear ..)), lower, ?_, ?_⟩
  · intro g v
    obtain ⟨f,hf,hg,hx,e⟩ := perturbCrossings v
    exact (lower (affineDrawing hf hg hx)).trans_eq ((affine_count hf hg hx).trans e)
  · obtain ⟨f,hf,hg,hx,e⟩ := witnessX l m n
    exact ⟨f,hf,hg,hx,e,(affine_count hf hg hx).trans e⟩

theorem two (m n : ℕ) : Optimal 2 m n :=
  optimal_of_exact (exact_through_two (by omega)).1
theorem three (m n : ℕ) : Optimal 3 m n := optimal_of_exact (k3mn m n).1
theorem four (m n : ℕ) : Optimal 4 m n := optimal_of_exact (k4mn m n).1
theorem five (m n : ℕ) : Optimal 5 m n := optimal_of_exact (k5mn m n).1
theorem six (m n : ℕ) : Optimal 6 m n := optimal_of_exact (k6mn m n).1
theorem seven (m n : ℕ) : Optimal 7 m n := optimal_of_exact (k7mn m n).1

theorem through_seven (h : min l (min m n) ≤ 7) : Optimal l m n :=
  optimal_of_exact (exact_through_seven h).1

#print axioms two
#print axioms three
#print axioms four
#print axioms five
#print axioms six
#print axioms seven
#print axioms through_seven
end
end Harborth.TripArc.Headline
