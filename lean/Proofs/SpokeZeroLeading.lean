import SpokeZeroEval

/-! Constant and linear coefficients of the two-edge vanishing equations.
The spoke samples include the clearing factors on the moving terminals. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def layer (F : Index a d h → Index a d h → K[X]) (n : ℕ) (p q : Index a d h) :=
  (F p q).coeff n

theorem sample_spoke (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (i : Fin (2*h+1)) (u : Grid.Term (2*a+1) (2*d)) (p : Index a d h) :
    sample G z (Pencil.starC i u) p = sp p G u (z i) := by
  cases u <;> rfl

theorem leading_spokes (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : Index a d h → Index a d h → K[X])
    (ne : ∃ i j, (F i j).coeff 0 ≠ 0)
    (sym : ∀ i j, F i j = F j i) (diag : ∀ i, F i i = 0)
    (tests : ∀ e f, Pencil.Meets D e f →
      ∑ i, ∑ j, F i j * sample G z e i * sample G z f j = 0) :
    LeadingSpokes G z D (layer F 0) (layer F 1) := by
  constructor
  · obtain ⟨p,q,t⟩ := ne
    exact fun hz => t (congrFun (congrFun hz p) q)
  · intro p q; rw [layer,sym,layer]
  · intro p; rw [layer,diag,coeff_zero]
  · intro i j u v meet
    have e := congrArg (fun f : K[X] => f.coeff 0) (tests _ _ meet)
    simpa only [finsetSum_coeff,poly_const,sample_spoke,sp0,coeff_zero,layer] using e
  · intro i j u v meet
    have e := congrArg (fun f : K[X] => f.coeff 1) (tests _ _ meet)
    simpa only [finsetSum_coeff,mul_one_coeff,poly_const,sample_spoke,sp0,sp1,coeff_zero,
      layer,add_mul] using e

theorem sample_grid (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (v : Fin (2*a+1) × Fin (2*d)) (p : Index a d h) :
    sample G z (.inl v) p = gp p (G.t v.2) (G.s v.1) := rfl

theorem leading [CharP K 2] (G : Grid K 3 (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars 3 (2*d) (2*h+1)) (ht : ∀ j, G.t j ≠ 0)
    (F : Index 1 d h → Index 1 d h → K[X])
    (ne : ∃ i j, (F i j).coeff 0 ≠ 0)
    (sym : ∀ i j, F i j = F j i) (diag : ∀ i, F i i = 0)
    (tests : ∀ e f, Pencil.Meets D e f →
      ∑ i, ∑ j, F i j * sample G z e i * sample G z f j = 0) :
    Leading G z D (layer F 0) (layer F 1) := by
  have g (p : Index 1 d h) (j i) :
      (gp p (G.t j) (G.s i)).coeff 0 = g0 p (G.t j) (G.s i) :=
    gp0 p _ _ (ht j) (G.diff i j)
  refine ⟨leading_spokes G z D F ne sym diag tests,?_,?_⟩
  · intro i u v meet
    have e := congrArg (fun f : K[X] => f.coeff 0) (tests _ _ meet)
    simpa only [finsetSum_coeff,poly_const,sample_spoke,sample_grid,sp0,g,coeff_zero,layer] using e
  · intro v w meet
    have e := congrArg (fun f : K[X] => f.coeff 0) (tests _ _ meet)
    simpa only [finsetSum_coeff,poly_const,sample_grid,g,coeff_zero,layer] using e

#print axioms leading
end
end Harborth.BasePaper.Spoke
