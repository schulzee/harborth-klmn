import TenSquareCols
import TenFirstStrip
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

variable (D : Data K 9 10) (J : Arr K)
variable [CharP K 2] (i : Col) (Q : Tri K 9)
    (wd : Tri.Width 4 Q)
    (eq : ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value Q s y)

def slice (Q : Tri K 9) (a : Row) (y : K) := ∑ b, Q a b * y^b.val

include eq
lemma samples (k : ℕ) (y : K) :
    sample D J k (D.u i) (D.u i) y = ∑ a, wMoment D.x (k+a.val+2) * slice Q a y +
      ∑ a, wMoment D.x (k+a.val) * (y^2 * slice Q a y) := by
  have e (x : K) : Tri.value Q x y = ∑ a, x^a.val * slice Q a y := by
    simp only [Tri.value,slice,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [sample,eq,e,CharTwo.add_sq,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [wMoment,sum_mul,← sum_add_distrib,pow_add]
  exact sum_congr rfl fun _ _ => by ring

include wd
omit eq [CharP K 2] in
lemma high_zero (a : Row) (ha : 4 ≤ a.val) (y : K) : slice Q a y = 0 :=
  sum_eq_zero fun b _ => by rw [show Q a b = 0 by by_contra h; have := wd a b h; omega,zero_mul]

lemma simplified (k : ℕ) (hk : k ≤ 4) (y : K) :
    sample D J k (D.u i) (D.u i) y = ∑ a, wMoment D.x (k+a.val+2) * slice Q a y := by
  rw [samples D J i Q eq,add_eq_left]
  refine sum_eq_zero fun a _ => ?_
  by_cases h : 4 ≤ a.val
  · rw [high_zero Q wd a h,mul_zero,mul_zero]
  rw [wMoment,power_sum D.hx _ (by omega),if_neg (by omega),zero_mul]

lemma top_slice (y : K) : rowStrip J 5 (D.u i) (D.u i) y = slice Q 3 y := by
  rw [← row_top D J]
  change sample D J 3 _ _ _ = _
  rw [simplified D J i Q wd eq _ (by decide),sum_eq_single_of_mem 3 (mem_univ _)]
  · rw [wMoment,power_sum D.hx _ (by decide),if_pos (by decide),one_mul]
  intro a _ ne
  have z : a.val ≠ 3 := fun e => ne (Fin.ext e)
  by_cases h : 4 ≤ a.val
  · rw [high_zero Q wd a h,mul_zero]
  rw [wMoment,power_sum D.hx _ (by omega),if_neg (by omega),zero_mul]

lemma second_slice (y : K) : rowStrip J 4 (D.u i) (D.u i) y = slice Q 2 y := by
  refine add_right_cancel (b := (∑ a, D.x a) * rowStrip J 5 (D.u i) (D.u i) y) ?_
  rw [← row_next D J]
  change sample D J 4 _ _ _ = _
  rw [simplified D J i Q wd eq _ (by decide),top_slice D J i Q wd eq,
    ← sum_subset (subset_univ ({2,3} : Finset Row)) (by
      intro a _ ne
      simp only [mem_insert,mem_singleton,Fin.ext_iff] at ne
      by_cases h : 4 ≤ a.val
      · rw [high_zero Q wd a h,mul_zero]
      rw [wMoment,power_sum D.hx _ (by omega),if_neg (by omega),zero_mul]),
    sum_pair (by decide)]
  rw [wMoment,power_sum D.hx _ (by decide),if_pos (by decide),one_mul,wMoment,
    show 4+(3 : Row).val+2=9 by decide,moment_next D.hx (by decide)]

end
end Harborth.EvenStage.Ten.Square

