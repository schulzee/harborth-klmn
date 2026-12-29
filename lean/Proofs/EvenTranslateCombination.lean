import EvenTranslateCompare
import EvenTranslateLead
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

variable {ι : Type} [Fintype ι] (φ : K →+* Fr K) (A : ι → Array4 K m n)

def combination (w : ι → Fr K) : Array4 (Fr K) m n := fun i j k l =>
  ∑ t, w t * φ (A t i j k l)

lemma combo_ne {E : Type} [Field E] [Algebra K E] (ind : LinearIndependent K A) (w : ι → E) (hw : w ≠ 0) :
    (fun i j k l => ∑ t, w t * algebraMap K E (A t i j k l)) ≠ (0 : Array4 E m n) := by
  intro h
  apply hw
  funext t
  by_contra ne
  obtain ⟨g,_,he⟩ := LinearMap.exists_extend_of_notMem
    (p := (⊥ : Submodule K E)) (v := w t) (0 : (⊥ : Submodule K E) →ₗ[K] K)
    (by simpa using ne) 1
  have e : ∑ s, g (w s) • A s = 0 := by
    funext i j k l
    have hj := congrArg g (congrFun (congrFun (congrFun (congrFun h i) j) k) l)
    change g (∑ s, w s * algebraMap K E (A s i j k l)) = g 0 at hj
    rw [map_sum,map_zero] at hj
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hj
    rw [mul_comm (w s),mul_comm (g (w s))]
    change A s i j k l * g (w s) = g (algebraMap K E (A s i j k l) * w s)
    rw [← Algebra.smul_def]
    exact (g.map_smul (A s i j k l) (w s)).symm
  exact one_ne_zero (he.symm.trans (Fintype.linearIndependent_iff.mp ind _ e t))

lemma combination_ne (ind : LinearIndependent K A) (w : ι → Fr K) (hw : w ≠ 0) :
    combination φ A w ≠ 0 := by
  let : Algebra K (Fr K) := φ.toAlgebra
  exact combo_ne A ind w hw

lemma clear_family (Y : Array4 (Fr K) m n) (ne : Y ≠ 0) :
    ∃ (B : Array4 K[X] m n) (r : Fr K), B ≠ 0 ∧
      ∀ i j k l, inc (B i j k l) = r * Y i j k l := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰
    (fun p : I m × I m × I n × I n => Y p.1 p.2.1 p.2.2.1 p.2.2.2)
  have nd : inc (d:K[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr (nonZeroDivisors.ne_zero d.property)
  have hh (i j k l) : ∃ p : K[X], inc p = inc (d:K[X]) * Y i j k l := by
    obtain ⟨p,hp⟩ := hd (i,j,k,l)
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose B h using hh
  refine ⟨B,inc (d:K[X]),?_,h⟩
  intro e
  apply ne
  funext i j k l
  have t := h i j k l
  rw [e] at t
  exact (mul_eq_zero.mp (t.symm.trans (map_zero _))).resolve_left nd
#print axioms combination_ne
end
end Harborth.EvenStage.OrderOne.Shift
