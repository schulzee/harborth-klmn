import PoleCoefficientsMoments
import EvenStageDetector

/-! Card 224, Lemma 1. The first J weighted moments vanish exactly
for evaluation vectors of polynomials of degree below n−J. If J≥n,
the only admissible polynomial is zero, including for an empty list. -/
namespace Harborth.EvenStage.Positive.Filtration
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
variable {K ι : Type} [Field K] {N : ℕ}

theorem moment_iff_fin {y : Fin N → K} (hy : Function.Injective y)
    (f : Fin N → K) (J : ℕ) :
    (∀ t < J, ∑ i, lagrangeWeight y i * y i ^ t * f i = 0) ↔
    ∃ P : K[X], P.degree < ↑(N-J) ∧ ∀ i, P.eval (y i) = f i := by
  constructor
  · intro hz
    by_cases all : N ≤ J
    · have z : (fun i => lagrangeWeight y i * f i) = 0 := by
        apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy
        intro i
        exact Eq.trans (sum_congr rfl fun j _ => mul_right_comm _ _ _) (hz i.val (by omega))
      refine ⟨0,by simp,fun i => ?_⟩
      rw [eval_zero]
      exact ((mul_eq_zero.mp (congrFun z i)).resolve_left (lagrangeWeight_ne_zero hy i)).symm
    by_cases h : J = 0
    · subst J
      refine ⟨Lagrange.interpolate univ y f,?_,fun i =>
        Lagrange.eval_interpolate_at_node f hy.injOn (mem_univ i)⟩
      simpa using Lagrange.degree_interpolate_lt f (s:=univ) hy.injOn
    obtain ⟨P,hP,hf⟩ := Harborth.PoleCoefficients.interpolate_null hy
      (b:=N-J-1) (by omega) f (fun t ht => hz t (by omega))
    refine ⟨P,?_,hf⟩
    by_cases z : P = 0
    · simp [z]
    exact (natDegree_lt_iff_degree_lt z).mp (by omega)
  · rintro ⟨P,hP,hf⟩ t ht
    by_cases z : P = 0
    · simp [← hf,z]
    have deg := (natDegree_lt_iff_degree_lt z).mpr hP
    have small : (X^t * P).natDegree ≤ N-2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    simpa only [eval_mul,eval_pow,eval_X,hf,mul_assoc] using
      sum_lagrange_eq_zero hy (by omega) small

variable [Fintype ι] [DecidableEq ι]

theorem moment_iff {y : ι → K} (hy : Function.Injective y) (f : ι → K) (J : ℕ) :
    (∀ t < J, ∑ i, lagWt y i * y i ^ t * f i = 0) ↔
    ∃ P : K[X], P.degree < ↑(Fintype.card ι-J) ∧ ∀ i, P.eval (y i) = f i := by
  let e := (Fintype.equivFin ι).symm
  have wt (i) : lagrangeWeight (y ∘ e) i = lagWt y (e i) := by
    rw [← lagWt_eq_lagrangeWeight]
    unfold lagWt
    congr 1
    exact prod_equiv e (by simp) (fun _ _ => rfl)
  have sums (t : ℕ) :
      (∑ i, lagWt y i * y i ^ t * f i) =
      ∑ i, lagrangeWeight (y ∘ e) i * (y ∘ e) i ^ t * (f ∘ e) i := by
    rw [← e.sum_comp]
    simp only [wt,Function.comp_apply]
  simp_rw [sums]
  rw [moment_iff_fin (hy.comp e.injective) (f ∘ e) J]
  exact exists_congr fun P => and_congr_right fun _ =>
    (e.surjective.forall (p:=fun i => P.eval (y i) = f i)).symm

#print axioms moment_iff
end Harborth.EvenStage.Positive.Filtration
