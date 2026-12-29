import SplitAllSpecialization

/-! Lemma 3.3. Use a common ring of definition for specialization.
Choose the columns over the source field before extending the matrix. -/
namespace Harborth.Even47
open Matrix Module LinearMap
variable {I J R k L : Type} [Fintype I] [Fintype J] [CommRing R] [Field k] [Field L]

theorem specialize_rank (incl : R →+* k) (hincl : Function.Injective incl)
    (ev : R →+* L) (M : Matrix I J R) :
    (M.map ev).rank ≤ (M.map incl).rank :=
  SplitAll.Marked.specialize incl hincl ev M

theorem extend_rank (incl : k →+* L) (M : Matrix I J k) :
    (M.map incl).rank = M.rank := by
  apply le_antisymm
  · simpa using specialize_rank (RingHom.id k) Function.injective_id incl M
  · simpa using specialize_rank incl incl.injective (RingHom.id k) M

theorem extend_nullity (incl : k →+* L) (M : Matrix I J k) :
    finrank L (ker (M.map incl).mulVecLin) = finrank k (ker M.mulVecLin) := by
  have h := (M.map incl).mulVecLin.finrank_range_add_finrank_ker
  have g := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h g
  change (M.map incl).rank + _ = _ at h
  change M.rank + _ = _ at g
  rw [extend_rank] at h
  exact Nat.add_left_cancel (h.trans g.symm)

#print axioms specialize_rank
#print axioms extend_rank
#print axioms extend_nullity
end Harborth.Even47
