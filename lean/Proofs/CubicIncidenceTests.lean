import CubicIncidenceWeight
import CubicIncidenceCollapse
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Coupled
variable {h : ℕ}
    (G : Grid K 11 8) (A : MatrixU K 5 4 h)
    (D : TripArc.Stars 11 8 (2*h+1))

def coord (R : Pairing K 11 8) (t : Fin 8) (e f : ℕ) (j : Fin 8) :=
  ∑ p, lagrangeWeight G.s p *
    (∑ q, lagrangeWeight G.s q * ((G.s p + G.s q) * R p t q j) * G.s q ^ f) * G.s p ^ e

lemma coord_test (R : Pairing K 11 8) (t : Fin 8) (e f : ℕ) (b : ℕ) :
    (∑ j, lagrangeWeight G.t j * coord G R t e f j * G.t j ^ b) =
      ∑ p, ∑ q, ∑ j, lagrangeWeight G.s p * G.s p ^ e * lagrangeWeight G.s q *
        lagrangeWeight G.t j * G.t j ^ b * G.s q ^ f * (G.s p + G.s q) * R p t q j := by
  simp only [coord,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
  ring

variable [CharP K 2] (ht : ∀ i, G.t i ≠ 0) (c : K) (hc : c ≠ 0)
    (scalar : ∀ r x y, x ≠ 0 → x+y ≠ 0 → highest A 3 r x y =
      (∏ j, (r + G.t j)) * (r+y) * c)
include ht hc scalar

theorem incidence_tests (ho : Terminal G D A 3) (t j : Fin 8) :
    let E := evenData D G.s G.t G.hs G.ht
    Tests G.s (fun p q => E.matrix p t q j - E.matrix p t q t) := by
  intro E e he f hf
  obtain ⟨k,eq⟩ := Moments.oneFree G.ht
    (fun i => lagrangeWeight G.t i * coord G E.matrix t e f i) t (by decide) (by
      intro b hb
      rw [coord_test]
      have hz := flow_zero G A D ho t e b f he hb hf
      rw [flow_sum G A ht c scalar] at hz
      exact (mul_eq_zero.mp hz).resolve_right hc)
  have cn (i) := mul_left_cancel₀ (lagrangeWeight_ne_zero G.ht i) (eq i)
  have s := sub_eq_zero.mpr ((cn j).trans (cn t).symm)
  simpa only [coord,mul_sub,sub_mul,sum_sub_distrib] using s

theorem incidence_collapse [Algebra (ZMod 2) K] (ind : AlgebraicIndependent (ZMod 2) G.s)
    (ho : Terminal G D A 3) (t : Fin 8) :
    ∃ η, Collapse (evenData D G.s G.t G.hs G.ht) t η :=
  collapse_of_tests _ t ind (incidence_tests G A D ht c hc scalar ho t)

#print axioms incidence_tests
#print axioms incidence_collapse
end
end Harborth.BasePaper.Spoke.Cubic
