import TwoEven47QMatrix
namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Module Matrix Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]

theorem boundQ (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Qspace B l y b l t):ℤ) ≤ D y (dualGraphs (B.cells.block l b)) t := by
  obtain ⟨k,rfl⟩ : ∃ k', k = k'+2 := ⟨k-2,by omega⟩
  let M := fun c => (B.cells.block l b c)ᵀ
  let A := mat y M t (n-t)
  let e := projectQ.domRestrict (Qspace B l y b l t)
  have sub : LinearMap.range e ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext w
    exact (test_mat B l y b v.val v.property w.1 w.2).symm.trans
      (test_zero B l y b hl v.val v.property w.1 w.2)
  have hd := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (injQ B l y b hl)] at hd
  change _ ≤ D y (fun i => graph (M i).mulVecLin) t
  rw [← rect_nullity y _ hy ht,matrix_nullity y M]
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  change _ ≤ _ - (A.rank:ℤ)
  refine le_trans (Int.ofNat_le.mpr hd) ?_
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast le_of_eq h

theorem beforeQ (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
    (x : A k → Z) (hg : ∀ i, y i ∈ ground l) (hx : AlgebraicIndependent F (Sum.elim x l))
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Qspace B l y b x t):ℤ) ≤ D y (dualGraphs (B.cells.block l b)) t :=
  le_trans (Int.ofNat_le.mpr (specializeQ B l y b x hg hx t)) (boundQ B l y b hk hl hy ht)

#print axioms boundQ
#print axioms beforeQ
end
end Harborth.TwoEven47.TraceSystem
