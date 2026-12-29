import CubicValClear
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Harborth.Paper1 Harborth.Family.Separation Polynomial
noncomputable section
variable {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra (MvPolynomial (Fin 10) k) K] [IsFractionRing (MvPolynomial (Fin 10) k) K]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Algebra k L]
    {s : Fin 11 → L} {c : L} {ρ : Fin 4 → L}

variable (inc : ∀ x : k, algebraMap k L x = algebraMap K[X] L (C (emb k K x)))
variable (hs : Function.Injective s) (h0 : s 0 = algebraMap K[X] L X)
    (hn : ∀ i, s i.succ = algebraMap K[X] L (C (other k K i)))
include inc hs h0 hn


theorem cleared_mid [CharP L 2] (eq : midEq k s c ρ) (t : Fin 4) :
    let w := weights (other k K) (different k K)
    ∃ (F : Fin 10 → K) (G : Fin 4 → K),
      algebraMap K[X] L (w.D * X) * ρ t =
        c * algebraMap K[X] L (w.mid 0 F) + algebraMap K[X] L w.D * linField G ρ := by
  let w := weights (other k K) (different k K)
  let f := algebraMap K[X] L
  obtain ⟨_,en⟩ := weight_eq (different k K) hs h0 hn
  obtain ⟨A,B,z⟩ := eq t
  let G := fun j => ∑ i, other k K i * emb k K (B i j)
  have lin : linField G ρ = ∑ i : Fin 10, s i.succ * ∑ j, B i j • ρ j := by
    simp only [G,linField,map_sum,map_mul,Finset.sum_mul,Algebra.smul_def,inc,← hn]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  refine ⟨fun i => other k K i ^ 4 * emb k K (A i),G,?_⟩
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  refine Eq.trans (b:=f w.D * (s 0 * ρ t + ∑ i : Fin 10, s i.succ *
    (A i • mainPart s c i.succ + ∑ j, B i j • ρ j))) ?_ (by rw [z,mul_zero])
  rw [map_mul,← h0,lin,Weights.mid,map_zero,mul_zero,zero_add,map_sum]
  conv_rhs => rw [mul_add]
  congr 1
  · exact mul_assoc _ _ _
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mainPart,Algebra.smul_def,inc,map_mul,map_pow,← hn,← en]
  unfold f w
  ring

theorem scalar [CharP k 2] [CharP L 2] (h : highEq k s c ρ) (m : midEq k s c ρ) :
    c = 0 ∧ ρ = 0 := by
  obtain ⟨a,A,B,B',nz,high⟩ := cleared_high inc hs h0 hn h
  choose F G e using cleared_mid inc hs h0 hn m
  exact Harborth.Family.Separation.field _ c ρ a A B B' (fun _ => 0) F G (fun _ => nz) high e

#print axioms scalar
end
end Harborth.BasePaper.Spoke.Cubic.Val

