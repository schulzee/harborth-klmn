import CubicIncidenceTriple
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]
open MvPolynomial
variable [Algebra (ZMod 2) K]

lemma specialized {x : Row → K} (hx : AlgebraicIndependent (ZMod 2) x)
    (D : Row → Row → ZMod 2) (z : Tests x (fun p q => algebraMap (ZMod 2) K (D p q)))
    (a b p i j q : Row) (w : Row → ZMod 2) : six w D a b p i j q = 0 := by
  have e : six (fun i => (X i : MvPolynomial Row (ZMod 2))) (fun p q => C (D p q)) a b p i j q = 0 := by
    apply (show Function.Injective (aeval x : MvPolynomial Row (ZMod 2) →ₐ[ZMod 2] K) from hx)
    simpa only [six,tri,map_add,map_mul,map_sub,aeval_X,aeval_C,map_zero] using
      six_zero hx.injective _ z a b p i j q
  simpa only [six,tri,map_add,map_mul,map_sub,eval_X,eval_C,map_zero] using
    congrArg (MvPolynomial.eval w) e

lemma decomposition {x : Row → K} (hx : AlgebraicIndependent (ZMod 2) x)
    (D : Row → Row → ZMod 2) (z : Tests x (fun p q => algebraMap (ZMod 2) K (D p q))) :
    ∃ f g : Row → ZMod 2, ∀ i j, i ≠ j → D i j = f i + g j := by
  apply Switch.offdiag
  intro a b i j ai aj bi bj
  obtain ⟨p,q,hp,hq⟩ := Switch.fill a b i j
  simp only [mem_insert,mem_singleton,not_or] at hp hq
  let w := fun v : Row => if v = p ∨ v = i ∨ v = j then (1 : ZMod 2) else 0
  have h := specialized hx D z a p b i q j w
  simp only [six,tri,w,Ne.symm hp.1,Ne.symm hp.2.1,ai,aj,bi,bj,hq.2.2.2.2,
    hq.2.2.1,hq.2.2.2.1,or_true,true_or,or_false,if_true,if_false] at h
  linear_combination -h
end
end Harborth.BasePaper.Spoke.Cubic
