import BaseRank

namespace Harborth.BasePaper
open Module

/-- The diagonal vanishes outside the AC edges. At vertices in A it is
constant on opposite pairs. Edges outside A can be fixed by the mate map.
Pairs crossing the boundary of AC contribute zero free coordinates. -/
structure Opposite {K : Type} [Field K] {e : ℕ}
    (W : Submodule K (Fin e → K)) (L : ℕ) where
  S : Finset (Fin e)
  size : S.card = 2 * L
  mate : Fin e → Fin e
  inv : Function.Involutive mate
  free : ∀ i ∈ S, i ≠ mate i
  zero : ∀ v : W, ∀ i ∉ S, v.val i = 0
  same : ∀ v : W, ∀ i ∈ S, v.val i = v.val (mate i)

theorem oppositeDim {K : Type} [Field K] {e L : ℕ}
    (W : Submodule K (Fin e → K)) (D : Opposite W L) : finrank K W ≤ L := by
  let S := D.S
  let reps := S.filter fun i => D.mate i ∈ S ∧ i < D.mate i
  have bound : reps.card ≤ L := by
    have incl : reps ∪ reps.image D.mate ⊆ S := by
      intro i hi
      rcases Finset.mem_union.mp hi with j | j
      · exact (Finset.mem_filter.mp j).1
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp j
      exact (Finset.mem_filter.mp hk).2.1
    have dis : Disjoint reps (reps.image D.mate) := by
      apply Finset.disjoint_left.mpr
      intro i hi j
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp j
      have lt := (Finset.mem_filter.mp hi).2.2
      rw [D.inv] at lt
      exact lt_asymm lt (Finset.mem_filter.mp hk).2.2
    have h := Finset.card_le_card incl
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ D.inv.injective,
      show S.card = 2*L from D.size] at h
    omega
  let proj := (LinearMap.funLeft K K (fun i : reps => i.val)).comp W.subtype
  have inj : Function.Injective proj := by
    intro v w eq
    have agree (i) (hi : i ∈ reps) : v.val i = w.val i := congrFun eq ⟨i,hi⟩
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · by_cases hm : D.mate i ∈ S
      · rcases lt_or_gt_of_ne (D.free i hi) with lt | gt
        · exact agree i (Finset.mem_filter.mpr ⟨hi,hm,lt⟩)
        rw [D.same v i hi,D.same w i hi]
        exact agree _ (Finset.mem_filter.mpr ⟨hm,by rw [D.inv]; exact ⟨hi,gt⟩⟩)
      rw [D.same v i hi,D.same w i hi,D.zero v _ hm,D.zero w _ hm]
    rw [D.zero v _ hi,D.zero w _ hi]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi, Fintype.card_coe] at dim
  exact dim.trans bound

#print axioms oppositeDim
end Harborth.BasePaper
