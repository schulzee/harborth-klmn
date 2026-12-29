import ThreeOdd47PMoment

namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Matrix Module Harborth.EvenStage.Positive.Filtration
open Harborth.ThreeOdd47.PDiv (Source moment moment_zero expand_first quot injP)
open Harborth.Paper2 Harborth.Paper1
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

set_option maxHeartbeats 800000 in
theorem matrixP (hk : 2 ≤ k) (hl : Function.Injective l) (f : Source B l y b t)
    (i : Fin (n-t)) (g : BoxIndex k) :
    moment B l y b hk f i g = (mat y (B.cells.block l b) t (n-t)).mulVecLin
      (quot B l y b t hk f) (i,g) := by
  simp only [moment,expand_first B l y b hk hl,mulVecLin_apply,mulVec,dotProduct,mat,of_apply,
    BipTable.cells,Cells.block,phi,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs =>
    enter [2,e]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  simp only [pow_add,weight_eq,lagWt_eq_lagrangeWeight]
  ring

theorem boundP (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Pspace B l y b l t):ℤ) ≤ D y (graphs (B.cells.block l b)) t := by
  let M := B.cells.block l b
  let A := mat y M t (n-t)
  let e := quot B l y b t hk
  have sub : LinearMap.range e ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext w
    exact (matrixP B l y b hk hl v w.1 w.2).symm.trans
      (moment_zero B l y b hk hl v w.1 w.2)
  have hd := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (injP B l y b hk hl)] at hd
  change _ ≤ D y (fun i => graph (M i).mulVecLin) t
  rw [← rect_nullity y _ hy ht,matrix_nullity y M]
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  change _ ≤ _ - (A.rank:ℤ)
  refine le_trans (Int.ofNat_le.mpr hd) ?_
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast le_of_eq h

theorem beforeP (x : A k → Z) (hg : ∀ i, y i ∈ ground l) (hx : AlgebraicIndependent F (Sum.elim x l))
    (hk : 2 ≤ k) (hl : Function.Injective l) (hy : Function.Injective y) (ht : t ≤ n) :
    (finrank Z (Pspace B l y b x t):ℤ) ≤ D y (graphs (B.cells.block l b)) t :=
  le_trans (Int.ofNat_le.mpr (specializeP B l y b x hg hx t)) (boundP B l y b hk hl hy ht)

#print axioms boundP
#print axioms beforeP
end
end Harborth.TwoEven47.TraceSystem
