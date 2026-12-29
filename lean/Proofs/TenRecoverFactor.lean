import TenRecoverStrip
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

namespace Recovery
lemma coeff_row (fit : Fits D J) (s v : K) (i : Fin 3) : (∑ j, coeff J i j * s^i.val * v^j.val) =
      V J ⟨i.val,by omega⟩ 1 v * s^i.val := by
  have kill (j : Fin 7) (hj : 4 ≤ j.val) : J 5 j ⟨i.val,by omega⟩ 1 = 0 := by
    by_contra nz
    have b := fit.cap _ _ _ _ nz
    unfold Cap at b
    have five : (5 : OrderOne.Shift.I 6).val = 5 := rfl
    omega
  simp [Fin.sum_univ_succ,coeff,V,kill 4 (by decide),kill 5 (by decide),kill 6 (by decide)]
  ring

lemma qval_coeff (fit : Fits D J) (s v : K) : qVal (coeff J) s v =
    V J 0 1 v + V J 1 1 v*s + V J 2 1 v*s^2 := by
  unfold qVal
  simp only [coeff_row fit]
  simp [Fin.sum_univ_succ]
  ring

lemma leading (fin : Final J) (P : Fin 3 → Fin 3 → K) (eq : P 2 = cubic J) (v : K) :
    V J 3 0 v = P 2 0 + P 2 1 * v + P 2 2 * v^2 := by
  have kill (j : Fin 7) (hj : 3 ≤ j.val) : J 5 j 3 0 = 0 := by
    by_contra nz
    have b := ((fin _ _ _ _ nz).2.2 rfl).2 rfl
    omega
  simp [V,Fin.sum_univ_succ,kill 3 (by decide),kill 4 (by decide),kill 5 (by decide),
    kill 6 (by decide),eq,cubic]
  ring

lemma factor [CharP K 2] (fit : Fits D J) (fin : Final J) (z : ∀ s v, colStrip J 5 s v s = 0)
    (s v y : K) : colStrip J 5 s v y = (s+y)*qVal (coeff J) s v := by
  have eq := z s v
  rw [expand fit fin] at eq
  rw [expand fit fin,qval_coeff fit]
  have h := sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact eq :
    V J 0 0 v + V J 1 0 v*s + V J 2 0 v*s^2 + V J 3 0 v*s^3 -
      s * (V J 0 1 v + V J 1 1 v*s + V J 2 1 v*s^2) = 0)
  rw [h,add_mul]

lemma lead_eq [Infinite K] [CharP K 2] (fit : Fits D J) (fin : Final J)
    (z : ∀ s v, colStrip J 5 s v s = 0) (v : K) : V J 2 1 v = V J 3 0 v := by
  let A : Fin 4 → K := ![V J 0 0 v, V J 1 0 v + V J 0 1 v, V J 2 0 v + V J 1 1 v,
    V J 3 0 v + V J 2 1 v]
  let x (i : Fin 4) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have a : A 3 = 0 := by
    apply Harborth.ParallelSmallOdd.series_inj hx le_rfl (c:=A) _ 3
    intro i
    rw [← z (x i) v,expand fit fin]
    simp [A,Harborth.ParallelSmallOdd.series,Fin.sum_univ_succ]
    ring
  symm
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  exact a

end Recovery
end
end Harborth.EvenStage.Ten

