import Even47Rank
import Even47Table
import TwoEven47Mirror

/-! Specialization for the two diagonal systems. The equations at a node
are allowed to contain rational functions in all labels. Only the evaluation
nodes are specialized, so no denominator is evaluated at a new point. -/
namespace Harborth.ThreeOdd47
open Module Finset Matrix Harborth.EvenStage.Positive.Filtration
open Harborth.Even47 (F)
open Harborth.TwoEven47 (coeffs)
noncomputable section
variable {ι I J Z : Type} [Fintype ι] [Fintype I] [Fintype J] [Field Z]
variable (x l : ι → Z) (M : ι → Matrix I J Z) (h : ℕ)

def equations : Matrix (ι × I) (Fin h × J) Z :=
  Matrix.of fun r j => M r.1 r.2 j.2 * x r.1 ^ j.1.val

omit [Fintype ι] [Fintype I] in
theorem equations_eval (p : box Z J h) (i : ι) (r : I) :
    (equations x M h).mulVecLin (coeffs Z J h p) (i,r) =
      (M i).mulVecLin (ev (x i) p.val) r := by
  have e (j : J) : ev (x i) p.val j = ∑ t : Fin h, coeffs Z J h p (t,j) * x i ^ t.val :=
    Polynomial.eval_eq_sum_degreeLTEquiv (Polynomial.mem_degreeLT.mpr (mem_box.mp p.property j)) (x i)
  simp only [equations,mulVecLin_apply,mulVec,dotProduct,of_apply,e,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype ι] [Fintype I] in
theorem equations_dim :
    finrank Z (space x (fun i => LinearMap.ker (M i).mulVecLin) h) =
    finrank Z (LinearMap.ker (equations x M h).mulVecLin) := by
  let f := (box Z J h).subtype.comp (coeffs Z J h).symm.toLinearMap
  have inj : Function.Injective f :=
    (box Z J h).subtype_injective.comp (coeffs Z J h).symm.injective
  have e : (LinearMap.ker (equations x M h).mulVecLin).map f =
      space x (fun i => LinearMap.ker (M i).mulVecLin) h := by
    apply Submodule.ext
    intro p
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine mem_space.mpr ⟨((coeffs Z J h).symm q).property,fun i => LinearMap.mem_ker.mpr ?_⟩
      funext r
      have t := equations_eval x M h ((coeffs Z J h).symm q) i r
      rw [LinearEquiv.apply_symm_apply,LinearMap.mem_ker.mp hq] at t
      exact t.symm
    intro hp
    obtain ⟨b,g⟩ := mem_space.mp hp
    let v : box Z J h := ⟨p,b⟩
    refine ⟨coeffs Z J h v,LinearMap.mem_ker.mpr ?_,?_⟩
    · funext ⟨i,r⟩
      rw [equations_eval]
      exact congrFun (LinearMap.mem_ker.mp (g i)) r
    · change ((coeffs Z J h).symm (coeffs Z J h v)).val = p
      rw [LinearEquiv.symm_apply_apply]
  rw [← e]
  exact (Submodule.equivMapOfInjective f inj _).finrank_eq.symm

theorem specialize [Algebra F Z] (hx : AlgebraicIndependent F (Sum.elim x l))
    (hm : ∀ i r j, M i r j ∈ IntermediateField.adjoin F (Set.range l)) :
    finrank Z (space x (fun i => LinearMap.ker (M i).mulVecLin) h) ≤
      finrank Z (space l (fun i => LinearMap.ker (M i).mulVecLin) h) := by
  let L := IntermediateField.adjoin F (Set.range l)
  have gen : AlgebraicIndependent L x := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hx).2
  let P : Matrix (ι × I) (Fin h × J) (MvPolynomial ι L) :=
    Matrix.of fun i j => MvPolynomial.C (⟨M i.1 i.2 j.2,hm _ _ _⟩ : L) *
      MvPolynomial.X i.1 ^ j.1.val
  let E := fun t : ι → Z => (MvPolynomial.aeval (R:=L) t).toRingHom
  have entry (t : ι → Z) : P.map (E t) = equations t M h := by
    ext i j
    simp only [P,E,equations,Matrix.map_apply,of_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,map_mul,map_pow,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
    rfl
  have hle := Even47.specialize_rank (E x) gen (E l) P
  rw [entry,entry] at hle
  have left := (equations x M h).mulVecLin.finrank_range_add_finrank_ker
  have right := (equations l M h).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank] at left right
  rw [equations_dim,equations_dim]
  omega

#print axioms equations_dim
#print axioms specialize
end
end Harborth.ThreeOdd47
