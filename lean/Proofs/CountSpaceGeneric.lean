import CountSpace

/-! Card 224, Lemma 1. A full-rank minor of projected evaluations
at one point stays nonsingular off a finite exceptional set. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
variable {K α : Type} [Field K] [Fintype α]
noncomputable section

private lemma linear_eval {β : Type} (A : (α → K) →ₗ[K] (β → K))
    (p : α → K[X]) (i : β) :
    ∃ f : K[X], ∀ z : K, f.eval z = A (ev z p) i := by
  classical
  refine ⟨∑ j, p j * C (A (Pi.single j 1) i),fun z => ?_⟩
  have decomp : ev z p = ∑ j, (p j).eval z • (Pi.single j 1 : α → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [decomp,map_sum]
  simp [eval_finsetSum,Finset.sum_apply]

variable (V : Submodule K (α → K[X])) (W : Submodule K (α → K)) (z₀ : K)

theorem generic_rank :
    ∃ bad : Finset K, ∀ z ∉ bad, finrank K ((V.map (ev z₀)).map W.mkQ) ≤
      finrank K ((V.map (ev z)).map W.mkQ) := by
  classical
  let S (z : K) := (V.map (ev z)).map W.mkQ
  let n := finrank K (S z₀)
  let b : S z₀ ≃ₗ[K] (Fin n → K) := (finBasis K (S z₀)).equivFun
  obtain ⟨π,hπ⟩ := (S z₀).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (S z₀).subtype_injective)
  let A := b.toLinearMap.comp π
  have pre (j : Fin n) : ∃ p ∈ V, A (W.mkQ (ev z₀ p)) = Pi.single j 1 := by
    let y := b.symm (Pi.single j 1)
    obtain ⟨v,⟨p,hp,rfl⟩,eq⟩ := y.property
    have fixed : π y.val = y := DFunLike.congr_fun hπ y
    refine ⟨p,hp,?_⟩
    rw [eq]
    change b (π y.val) = _
    rw [fixed]
    exact b.apply_symm_apply _
  choose p hp he using pre
  choose P hP using fun i j => linear_eval (A.comp W.mkQ) (p j) i
  let M : Matrix (Fin n) (Fin n) K[X] := Matrix.of P
  let B (z : K) := Matrix.of fun i j => A (W.mkQ (ev z (p j))) i
  have det (z : K) : M.det.eval z = (B z).det := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hP i j z
  have id0 : B z₀ = 1 := by
    ext i j
    simp only [B,Matrix.of_apply,he,Matrix.one_apply,Pi.single_apply]
  have nz : M.det ≠ 0 := by
    intro bad
    have h := det z₀
    rw [bad,eval_zero,id0,Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M.det.roots.toFinset,fun z hz => ?_⟩
  have nonzero : (B z).det ≠ 0 := by
    rw [← det]
    exact fun eq => hz (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr eq))
  let v (j : Fin n) : S z := ⟨W.mkQ (ev z (p j)),⟨_,⟨_,hp j,rfl⟩,rfl⟩⟩
  have li : LinearIndependent K v := by
    apply LinearIndependent.of_comp (A.comp (S z).subtype)
    exact Matrix.linearIndependent_cols_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (B z)).mpr (isUnit_iff_ne_zero.mpr nonzero))
  simpa only [Fintype.card_fin] using li.fintype_card_le_finrank

theorem exists_generic [Infinite K] (avoid : Finset K) :
    ∃ z ∉ avoid, finrank K ((V.map (ev z₀)).map W.mkQ) ≤
      finrank K ((V.map (ev z)).map W.mkQ) := by
  classical
  obtain ⟨bad,good⟩ := generic_rank V W z₀
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (avoid ∪ bad)
  exact ⟨z,fun h => hz (mem_union_left _ h),good z fun h => hz (mem_union_right _ h)⟩

#print axioms exists_generic
end
end Harborth.EvenStage.Positive.Filtration
