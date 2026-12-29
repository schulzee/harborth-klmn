import SpokeExtractReduced
import SpokeAlternation
import SpokeKeys
import EvenStageInversion

/-! K567 §4. Extract a single alternating odd pole from the leading spoke data.
The same coefficient and inverted row chart serve all tiers. -/
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
set_option maxHeartbeats 1600000

open Harborth.EvenStage

variable {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}

theorem pole [Infinite K] [CharP K 2] (data : Spoke.Data G D F m n L)
    (sy : ∀ p q, F p q = F q p) (van : Vanish G z D F)
    (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0) (ind : Tri.Independent G.s)
    (φ : K →+* Fr K) (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
    (ft : ∀ j, φ (G.t j) = cst K (G.t j)) (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) :
    ∃ C : Coeff K a d L, C ≠ 0 ∧
    C ∈ ((evenData D G.s G.t G.hs G.ht).along (root i₀ j₀)).space a d L 1 ∧
    ∃ (c : Fr K) (B : MatrixU K a d h), c ≠ 0 ∧
      (∀ p q, B p q = B q p) ∧ Active L B ∧ (∀ p q, B p q ≠ 0 → U F n p q ≠ 0) ∧
      (∀ p q, Red (c * φ (U F n p q) * scale K p * scale K q) (B p q)) ∧
      (∀ u s v y, initial B u s v y = (u+v)*(s+y)*EvenStage.eval C u s v y) := by
  obtain ⟨c,B,J,r⟩ := reduced data sy van hs ht φ fs ft
  let E := evenData D G.s G.t G.hs G.ht
  have keys : Keys.Tests (E.along (root i₀ j₀)) L (fun u s v y => (u+v)*(s+y)*val J u s v y) := by
    simp_rw [← r.factor]
    exact Keys.tests D data hs ht φ fs ft c (initial B) r.red i₀ j₀
  have := data.bound
  have := data.strict
  obtain ⟨C,ev,cn⟩ := alternation E (root i₀ j₀) (by omega) (by omega) (by omega)
    (path_root _ _) (evenData_orthogonal D _ _ _ _) (evenData_adj D _ _ _ _)
    ind r.sym r.cap r.cross keys
  refine ⟨C,cn r.nz,⟨?_,?_⟩,c,B,r.cn,r.sy,r.act,r.supp,r.coeff,?_⟩
  · intro p i q j pq ij bit
    rw [ev]
    exact r.cross p i q j pq ij bit
  · apply Keys.Tests.keys
    simp_rw [ev]
    exact keys
  · intro u s v y
    rw [ev,r.factor]

#print axioms pole
theorem nonzero_grid {F : PolyMat (Base a d h) a d h}
    (data : Spoke.Data (grid a d h) D F m n L)
    (sy : ∀ p q, F p q = F q p) (van : Vanish (grid a d h) (center a d h) D F)
    (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) :
    ∃ C : Coeff (Base a d h) a d L, C ≠ 0 ∧
      C ∈ ((evenData D (grid a d h).s (grid a d h).t (grid a d h).hs (grid a d h).ht).along
        (root i₀ j₀)).space a d L 1 := by
  let := Pencil.charTwo (2*a+1) (2*d) (2*h+1)
  let := Pencil.infinite (l:=2*a+1) (m:=2*d) (n:=2*h+1) (by omega)
  obtain ⟨φ,fs,ft⟩ := row_inverse_map a d h
  obtain ⟨C,nz,mem,_⟩ := pole data sy van (generic _ _ _).ns (generic _ _ _).nt
    (grid_row_independent a d h) φ fs ft i₀ j₀
  exact ⟨C,nz,mem⟩
#print axioms nonzero_grid
end
end Harborth.BasePaper.Spoke.Extract
