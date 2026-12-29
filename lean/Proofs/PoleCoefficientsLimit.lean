import PoleCoefficientsTests
import SpokeTransferClear
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}
    (D : Data K (2*a+1) (2*d))

abbrev Rat (K : Type) [Field K] := FractionRing K[X]
def inc (K : Type) [Field K] := algebraMap K[X] (Rat K)
def base (K : Type) [Field K] := (inc K).comp C

lemma inject (K : Type) [Field K] : Function.Injective (inc K) := IsFractionRing.injective _ _

lemma primitive {I : Type} [Fintype I] (c : I → Rat K) (ne : c ≠ 0) :
    ∃ (B : I → K[X]) (z : Rat K), (∀ i, inc K (B i) = z*c i) ∧
      (fun i => (B i).eval 0) ≠ 0 := by
  classical
  let A := fun i j => if i=j then c i else 0
  have hn : A ≠ 0 := by
    intro h; apply ne; funext i
    simpa [A] using congrFun (congrFun h i) i
  obtain ⟨B,z,_,e,i,j,hij⟩ := Harborth.BasePaper.Pencil.primitive_matrix A hn
  have he : i=j := by
    by_contra h
    have hz : B i j = 0 := by simpa [A,h] using e i j
    simp [hz] at hij
  subst j
  refine ⟨fun i => B i i,z,fun i => by simpa [A,inc] using e i i,?_⟩
  intro h; apply hij
  simpa [coeff_zero_eq_eval_zero] using congrFun h i

def samplePoly (B : Shape a d L → K[X]) (z : Ix a d) :=
  ∑ w, B w * basis X w (C (D.u z.2.2.1)) (C (D.x z.1)) (C (D.u z.2.2.2)) (C (D.x z.2.1))

lemma generic_sample (B : Shape a d L → K[X]) (c : Shape a d L → Rat K)
    (s : Rat K) (e : ∀ i, inc K (B i) = s*c i) (z : Ix a d) :
    inc K (samplePoly D B z) =
      s * observe D (base K) (family (inc K X) c) z := by
  simp only [samplePoly,map_sum,map_mul,e,basis,normalized,map_sub,map_add,map_one,map_pow,
    family,observe,base,RingHom.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

lemma zero_sample (B : Shape a d L → K[X]) (z : Ix a d) :
    (samplePoly D B z).eval 0 =
      observe D (RingHom.id K) (family 0 (fun i => (B i).eval 0)) z := by
  simp only [samplePoly,eval_finsetSum,eval_mul,basis,normalized,eval_sub,Polynomial.eval_add,eval_one,
    eval_pow,eval_C,eval_X,family,observe,RingHom.id_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]

lemma specialize (c : Shape a d L → Rat K) (ne : c ≠ 0)
    (h : Check D L (base K) (family (inc K X) c)) :
    ∃ b : Shape a d L → K, b ≠ 0 ∧ Check D L (RingHom.id K) (family 0 b) := by
  obtain ⟨B,s,e,nz⟩ := primitive c ne
  refine ⟨_,nz,?_,?_⟩
  · intro p i q j hp hi bit
    rw [← zero_sample]
    have z : samplePoly D B (p,q,i,j) = 0 := by
      apply inject K
      rw [generic_sample D B c s e,h.1 p i q j hp hi bit,mul_zero,map_zero]
    rw [z,eval_zero]
  intro j hj r t k l hr ht hk hl
  have z : ∑ p, C (weight D r t k l p) * samplePoly D B p = 0 := by
    apply inject K
    rw [map_sum,map_zero,← mul_zero s,← h.2 j hj r t k l hr ht hk hl,Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul,generic_sample D B c s e]
    simp only [base,RingHom.comp_apply]; ring
  have eq := congrArg (Polynomial.eval 0) z
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_zero,zero_sample,RingHom.id_apply] using eq
end
end Harborth.PoleCoefficients
