import EvenScalarDivision
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J L : Coeff K}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)

theorem functional_div (s : StageCaps a d (i+1) L) (div : Divide J L) (p q k l : ℕ) :
    G.functional φ ψ L p q (k+1) l + G.functional φ ψ L p q k (l+1) =
      G.functional φ ψ J p q k l := by
  unfold functional
  rw [add_add_add_comm]
  congr 1
  · unfold mom
    rw [← H_add_tri]
    congr 1
    funext x v y
    simp only [onCols,poly_div s div,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [onRows,poly_div s div,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

theorem horizontal_div (hd : 3 ≤ d) (s : StageCaps a d i J)
    (t : StageCaps a d (i+1) L) (div : Divide J L) :
    G.Horiz φ i (fun f g e h => G.functional φ ψ J (f+1) g e h +
      G.functional φ ψ J f (g+1) e h) (part a d L (d+1)) (part a d L d) := by
  intro f hf g e h he
  dsimp only
  rw [G.projection φ ψ s _ _ e _ he,G.projection φ ψ s _ _ e _ he]
  split
  next low => simp [G.P₀_below J (f+1) (by omega),G.P₀_below J f (by omega),mom,H]
  split
  next eq =>
    rw [show f+1 = d-2 by omega,G.P₀_low hd,G.P₀_below J f (by omega),
      part_div t div,show G.mom φ 0 (g+1) e h = 0 by simp [mom,H],add_zero]
    rfl
  rw [show f+1 = d-1 by omega,show f = d-2 by omega,G.P₀_high hd,G.P₀_low hd,
    part_div t div,part_div t div]
  simp only [mom,bracket,H,w,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => by ring

#print axioms functional_div
#print axioms horizontal_div
end
end Harborth.EvenScalar.Grid
