import SpokeDeltaSurvives
import SpokeDeltaTrace

/-! The inversion step of §5, Proposition no-pole. The common scalar
is chosen in the fraction field and retained throughout the two tree
terms. Red records an exact rational function regular at the origin,
so no topology, series convergence or passage to a limit is needed. -/
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}


theorem delta_reduction [Infinite K] [CharP K 2]
    (G : Grid K (2*a+1) (2*d)) (P : TripArc.Stars (2*a+1) (2*d) n)
    (U : Tensor K a d)
    (hs : ∀ i, φ (G.s i) = cst K (G.s i))
    (ht : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)
    (nz : ∀ j, G.t j ≠ 0) (hd : 0 < d) (ne : U ≠ 0)
    (tr : ∀ x y, ev _ x y (sample U x y) = 0)
    (zeros : Zeros G.s P G.t U) (bd : Boundary G P U) :
    ∃ V : Tensor K a d, V ≠ 0 ∧ V (Fin.last d) (Fin.last d) = 0 ∧
      Zeros G.s P (fun j => (G.t j)⁻¹) V ∧ ∀ k, Survives G.s P (fun j => (G.t j)⁻¹) V k := by
  obtain ⟨c,V,_,nv,b⟩ := primitive φ ne
  refine ⟨V,nv,b.corner tr,?_,b.survive G P hs ht nz hd bd⟩
  intro i j r t meet
  exact b.grid _ _ _ _ _ _ (inv_ne_zero (nz i)) (inv_ne_zero (nz j))
    (ht i) (ht j) (hs r) (hs t) (zeros i j r t meet)

#print axioms delta_reduction
end
end Harborth.BasePaper.Spoke.NoPole
