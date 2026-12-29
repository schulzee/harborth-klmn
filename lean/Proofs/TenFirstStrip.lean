import TenDefs
import ParallelSmallOddSeries
namespace Harborth.EvenStage.Ten
open Harborth.ParallelSmallOdd Finset
noncomputable section
variable {K : Type} [Field K]

lemma row_series (J : Arr K) (u s v y : K) :
    eval J u s v y = series (fun e : Fin 6 => rowStrip J e.val u v y) s := by
  unfold eval OrderOne.Shift.val series rowStrip
  simp only [smul_eq_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem (⟨k.val,k.isLt⟩ : Fin 6) (mem_univ _)]
  · simp; ring
  intro e _ ne
  rw [if_neg (by intro eq; exact ne (Fin.ext eq.symm)),mul_zero]

lemma rowStrip_divide [Infinite K] [CharP K 2] {J B : Arr K}
    (eq : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (u v y : K) : rowStrip J 5 u v y = (u+v)*rowStrip B 5 u v y := by
  let x (i : Fin 6) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  apply sub_eq_zero.mp
  apply series_inj hx le_rfl (c:=fun e : Fin 6 =>
    rowStrip J e.val u v y - (u+v)*rowStrip B e.val u v y) _ 5
  intro i
  have h := eq u (x i) v y
  rw [row_series,row_series,CharTwo.sub_eq_add] at h
  simp only [series,smul_eq_mul,mul_sum] at h
  simp only [series,smul_eq_mul,mul_sub,sum_sub_distrib]
  rw [h]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => by ring)

#print axioms rowStrip_divide
end
end Harborth.EvenStage.Ten
