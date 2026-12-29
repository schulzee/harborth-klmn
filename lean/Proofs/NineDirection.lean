import NineDirectionBridge

/-! Section 8, quadratic interpolation. Choose a single mask for all
evaluations in the second list, first for moving single sources, then for two fixed
positions. Omission affects only targets, never sources. -/
namespace Harborth.EvenStage.Nine
open Finset Direction
noncomputable section
variable {K I : Type} {n : ℕ} [Field K] [NeZero n] [Infinite K] [CharP K 2] [Algebra (ZMod 2) K]
    (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u) (F : Subfield K)
    (hu : ∀ i, u i ∈ F) (s : I → K) (hs : AlgebraicIndependent F s)
    (M : I → Mask) (P : Fin n → Fin 3 → K) (L : Fin n → Out → K)
    (eq : ∀ a, obs u (M a) ∅ 0 3 (Eight.atY P (s a)) = Eight.atY L (s a))
    (S : Finset (I)) (size : 2*n ≤ S.card) (O : Finset Ix) (ho : O.card ≤ 1) (Z : Mask)
include ind hu hs eq size ho

theorem one_direction (one : ∀ a ∈ S, ∃ i, Gauge (diff (M a) Z) {i} O) :
    ∃ B : Mask, (∀ a, Kernel u (diff (M a) B) O 0 (Eight.atY P (s a))) ∧
      ∀ a ∈ S, ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge (diff (M a) B) U O := by
  obtain ⟨W,w⟩ := project_system eq O Z
  choose! i g using one
  choose! N sup hit using fun a ha => normalize ind.injective ho _ _ (g a ha)
  have t (a) (ha : a ∈ S) (r) : pair u O (N a) (Eight.atY P (s a)) r =
      Eight.atY (W r) (s a) := by
    rw [← w]
    funext j; exact congrFun (hit a ha _).symm (r,j)
  obtain ⟨B,j,sub,h⟩ := Direction.one F hu s hs S size P ind.injective W N i sup t
  refine ⟨diff Z B,finish ind.injective ho Z B (fun a r => (w a r).trans (h _ _).symm),?_⟩
  intro a ha
  exact ⟨{i a,j},(card_insert_le _ _).trans (by simp),
    gauge_finish (g a ha) sub (by simp) (by simp)⟩

theorem two_positions (U : Finset Ix) (bound : U.card ≤ 2)
    (two : ∀ a ∈ S, Gauge (diff (M a) Z) U O) :
    ∃ B : Mask, (∀ a, Kernel u (diff (M a) B) O 0 (Eight.atY P (s a))) ∧
      ∀ a ∈ S, ∃ V : Finset Ix, V.card ≤ 2 ∧ Gauge (diff (M a) B) V O := by
  obtain ⟨W,w⟩ := project_system eq O Z
  obtain ⟨V,uv,_,v⟩ := exists_subsuperset_card_eq (subset_univ U) bound (by decide)
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp v
  choose! N sup hit using fun a ha => normalize ind.injective ho _ _ (two a ha)
  have t (a) (ha : a ∈ S) (r) : pair u O (N a) (Eight.atY P (s a)) r =
      Eight.atY (W r) (s a) := by
    rw [← w]
    funext k; exact congrFun (hit a ha _).symm (r,k)
  obtain ⟨B,sub,h⟩ := Direction.two F hu s hs S size P W N t ind.injective ij
    (fun a ha p q ne => sup a ha p q (fun h => ne (uv h)))
  refine ⟨diff Z B,finish ind.injective ho Z B (fun a r => (w a r).trans (h _ _).symm),?_⟩
  exact fun a ha => ⟨{i,j},v.le,gauge_finish (two a ha) sub uv (Subset.refl _)⟩

#print axioms one_direction
#print axioms two_positions
end
end Harborth.EvenStage.Nine
