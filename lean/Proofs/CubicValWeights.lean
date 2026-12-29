import FamilyField
import EvenStage
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Polynomial Harborth.Paper1 Harborth.Family.Separation Harborth.EvenStage
theorem weight_eq {K L : Type} [Field K] [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
    {a : Fin 10 → K} (ha : Function.Injective a) {s : Fin 11 → L} (hs : Function.Injective s)
    (h0 : s 0 = algebraMap K[X] L X) (hn : ∀ i, s i.succ = algebraMap K[X] L (C (a i))) :
    let w := weights a ha
    algebraMap K[X] L w.D * lagrangeWeight s 0 = 1 ∧
      ∀ i, algebraMap K[X] L w.D * lagrangeWeight s i.succ = algebraMap K[X] L (w.U i) := by
  let f := algebraMap K[X] L
  constructor
  · rw [lag_product,Fin.prod_univ_succ]
    simp only [ne_eq,not_true_eq_false,if_false,Fin.succ_ne_zero,not_false_eq_true,
      if_true,one_mul,h0,hn,weights,map_prod,map_sub]
    apply mul_inv_cancel₀
    refine Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_
    rw [← h0,← hn]
    exact hs.ne (Fin.succ_ne_zero i).symm
  intro i
  have del := weight_del (m:=10) s hs 0 i
  simp only [Fin.succAbove_zero] at del
  have eq : lagrangeWeight (s ∘ Fin.succ) i = f (C (lagrangeWeight a i)) := by
    let g := f.comp (C : K →+* K[X])
    change _ = g _
    simp only [lagrangeWeight,map_inv₀,map_prod,map_sub,Function.comp_apply,hn,g,
      RingHom.comp_apply,f]
  rw [eq] at del
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hs.ne (Fin.succ_ne_zero i)))
  rw [mul_left_comm, mul_comm (_ - _),del,hn,h0,← map_sub,← map_mul,← map_mul,weightNumerator,mul_comm (C (lagrangeWeight a i))]
#print axioms weight_eq
end Harborth.BasePaper.Spoke.Cubic.Val
