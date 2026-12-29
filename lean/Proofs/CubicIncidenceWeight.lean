import CubicIncidenceFlow
import CubicIncidenceTriple
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Coupled
variable {h : ℕ}
    (G : Grid K 11 8) (A : MatrixU K 5 4 h)
    (D : TripArc.Stars 11 8 (2*h+1))
variable [CharP K 2] (ht : ∀ i, G.t i ≠ 0) (c : K)
    (scalar : ∀ r x y, x ≠ 0 → x+y ≠ 0 → highest A 3 r x y =
      (∏ j, (r + G.t j)) * (r+y) * c)
include ht scalar

lemma col_table (e b f : ℕ) (y : Cell 5 4) (j : Fin 8) :
    table G A e b f y (.inr j) = 0 := by
  have hz : ∏ i, (G.t j + G.t i) = 0 :=
    prod_eq_zero (mem_univ j) (CharTwo.add_self_eq_zero _)
  rw [table,scalar _ _ _ (ht _) (sum_ne (a:=5) (d:=4) G _ _)]
  simp [Grid.w,hz]

lemma row_table (e b f : ℕ) (y : Cell 5 4) (p : Row) :
    table G A e b f y (.inl p) =
      lagrangeWeight G.s p * G.s p ^ e * lagrangeWeight G.s y.1 * lagrangeWeight G.t y.2 *
      G.t y.2 ^ b * G.s y.1 ^ f * (G.s p + G.s y.1) * c := by
  have nz : ∏ j, (G.s p + G.t j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => by rw [add_comm]; exact sum_ne (a:=5) (d:=4) G _ _
  rw [table,scalar _ _ _ (ht _) (sum_ne (a:=5) (d:=4) G _ _)]
  simp only [Grid.w,denL,Sum.elim_inl,mul_inv,Keys.den_lag]
  field_simp

lemma flow_sum (R : Pairing K 11 8) (t) (e b f : ℕ) :
    flow R t (table G A e b f) =
      (∑ p, ∑ q, ∑ j,
        lagrangeWeight G.s p * G.s p ^ e * lagrangeWeight G.s q * lagrangeWeight G.t j *
        G.t j ^ b * G.s q ^ f * (G.s p + G.s q) * R p t q j) * c := by
  simp only [flow,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,fill,
    col_table G A ht c scalar,row_table G A ht c scalar,
    sum_const_zero,ite_self,add_zero,ite_mul,zero_mul,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem t (mem_univ t)]
  · simp only [if_true]
    refine sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
    ring
  · intro i _ ne
    simp [ne]

#print axioms flow_sum
end
end Harborth.BasePaper.Spoke.Cubic
