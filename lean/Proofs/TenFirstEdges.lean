import TenFirstTransport
import TenColumnBase
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

variable [CharP K 2]
  {adj : Adjacency D.matrix} (F : Fits D J) (hp : Path P) (hl : D.lift = lift D.matrix P)
  (row : Data.ColumnTrace (m:=4) (n:=5) D adj (eval J))
  (zero : ∀ i s y, eval J (D.u i) s (D.u i) y = 0)

include row zero in
lemma column_zero {p q k l : ℕ} (a : p ≤ 5) (b : q < 5) (c : k ≤ 4) (e : l < 4) :
    D.quad D.lift (fun u s v y => eval J u s v y * u^p * v^q * (s^k * y^l - s^l * y^k)) = 0 := by
  have z := row (fun _ _ _ => 0) (by intros; rw [zero,mul_zero]) p q k l a b c e
  simpa only [CharTwo.sub_eq_add,Z,response,mul_zero,zero_mul,sum_const_zero] using z.symm

include row zero F hp hl in
lemma raw_two {p q l : ℕ} (a : p ≤ 5) (b : q < 5) (e : l ≤ 2) :
    raw D p q 2 l (eval J) = 0 := by
  have z := column_zero row zero a b (k:=3) (by decide) (l:=l) (by omega)
  have tr := fun k l (hk : k ≤ 1) (hl' : l ≤ 4) =>
    transport F hp hl a (q:=q) (by omega) hk hl'
  interval_cases l
  · suffices raw D p q 2 0 (eval J) + raw D p q 1 1 (eval J) + raw D p q 0 2 (eval J) = 0 by
      rwa [tr 1 1 (by decide) (by decide),add_zero,tr 0 2 (by decide) (by decide),add_zero] at this
    refine Eq.trans ?_ z
    simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',← map_add]
    congr 1
    funext u s v y
    simp only [Pi.add_apply,Pi.mul_apply,mono]
    ring
  · suffices raw D p q 2 1 (eval J) + raw D p q 1 2 (eval J) = 0 by
      rwa [tr 1 2 (by decide) (by decide),add_zero] at this
    refine Eq.trans ?_ z
    simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',← map_add]
    congr 1
    funext u s v y
    simp only [Pi.add_apply,Pi.mul_apply,mono]
    ring
  · refine Eq.trans ?_ z
    simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
    congr 1
    funext u s v y
    simp only [Pi.mul_apply,mono]
    ring

include row zero in
lemma raw_three {p q : ℕ} (a : p ≤ 5) (b : q < 5) :
    raw D p q 3 3 (eval J) = 0 := by
  refine Eq.trans ?_ (column_zero row zero a b (k:=4) (by decide) (l:=3) (by decide))
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply']
  congr 1
  funext u s v y
  simp only [Pi.mul_apply,mono]
  ring
end
end Harborth.EvenStage.Ten
