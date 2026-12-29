import CubicValRaw
import CubicValWeights
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Harborth.Paper1 Harborth.Family.Separation Polynomial
noncomputable section
variable {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Algebra k L]
    {s : Fin 11 → L} {c : L} {ρ : Fin 4 → L}

abbrev emb (k K : Type) [Field k] [Field K] [Algebra (MvPolynomial (Fin 10) k) K] :=
  (algebraMap (MvPolynomial (Fin 10) k) K).comp MvPolynomial.C
variable (inc : ∀ x : k, algebraMap k L x = algebraMap K[X] L (C (emb k K x)))
variable (hs : Function.Injective s) (h0 : s 0 = algebraMap K[X] L X)
    (hn : ∀ i, s i.succ = algebraMap K[X] L (C (other k K i)))
include inc hs h0 hn

theorem cleared_high [CharP k 2] [CharP L 2] (eq : highEq k s c ρ) :
    let w := weights (other k K) (different k K)
    ∃ (a : K) (A : Fin 10 → K) (B : Fin 4 → K) (B' : Fin 10 → Fin 4 → K),
      (∑ i, (w.U i).leadingCoeff^2 * A i ≠ 0) ∧
      c * algebraMap K[X] L (w.high a A) = algebraMap K[X] L w.D *
        (linField B ρ + ∑ i, algebraMap K[X] L (w.U i) * linField (B' i) ρ) := by
  let w := weights (other k K) (different k K)
  let f := algebraMap K[X] L
  obtain ⟨e0,en⟩ := weight_eq (different k K) hs h0 hn
  obtain ⟨A,B,nz,z⟩ := eq
  let b := fun i j => emb k K (B i j)
  have lin (i) : (∑ j, B i j • ρ j) = linField (b i) ρ := by
    simp only [linField,b,Algebra.smul_def,inc]
  refine ⟨emb k K (A 0),onRows (K:=K) (fun i : Fin 10 => A i.succ),b 0,
    fun i => b i.succ,detect _ 0 nz,?_⟩
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  refine Eq.trans (b:=f w.D ^ 2 * ∑ i, lagrangeWeight s i *
    (A i • mainPart s c i + ∑ j, B i j • ρ j)) ?_ (by rw [z,mul_zero])
  rw [Weights.high,map_add,map_sum,mul_add,mul_add,add_add_add_comm]
  conv_rhs => rw [Fin.sum_univ_succ,mul_add]
  congr 1
  · rw [lin,mainPart,Algebra.smul_def,inc,map_mul,map_pow]
    change f w.D * lagrangeWeight s 0 = 1 at e0
    change c * (f X ^ 3 * f _) + f w.D * _ = _
    rw [h0]
    change c * (f X ^ 3 * f (C (emb k K (A 0)))) + f w.D * linField (b 0) ρ = f w.D ^ 2 * (lagrangeWeight s 0 * (f (C (emb k K (A 0))) * (lagrangeWeight s 0 * (c * f X ^ 3)) + linField (b 0) ρ))
    linear_combination -(c * f X ^ 3 * f (C (emb k K (A 0))) *
      (f w.D * lagrangeWeight s 0 + 1) + f w.D * linField (b 0) ρ) * e0

  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin]
  simp only [mainPart,Algebra.smul_def,inc,onRows,map_mul,map_pow,← hn,← en]
  unfold f w b emb; simp only [RingHom.comp_apply]; ring
#print axioms cleared_high
end
end Harborth.BasePaper.Spoke.Cubic.Val

