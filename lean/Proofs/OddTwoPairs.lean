import OddTwoDefs
import SevenTrace
import SevenColumnSquare
import EvenStageDivide

namespace Harborth.EvenStage.OddTwo
open Harborth.PoleCoefficients OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {m d : ℕ} {D : Data K (2*m+1) (2*d)} {J : Arr K m d}

lemma pairs_of_alt (F : Alt4 J) (M : Submodule K (Func K))
    (ok : ∀ i j k l, J i j k l ≠ 0 →
      mono i.val k.val j.val l.val + mono j.val l.val i.val k.val ∈ M) :
    eval J ∈ M := by
  let b (i j : I (d+1)) (k l : I (m+1)) :=
    if i < j ∨ (i=j ∧ k<l) then J i j k l else 0
  have e (i j k l) : b i j k l + b j i l k = J i j k l := by
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,h.ne',h.not_gt]
    · subst j
      rcases lt_trichotomy k l with g|g|g
      · simp [b,g,g.not_gt]
      · subst l; simp [b,F.2]
      · simpa [b,g,g.not_gt] using F.1 i i l k
    · simpa [b,h,h.ne,h.ne',h.not_gt] using F.1 j i l k
  have repr : eval J = ∑ i, ∑ j, ∑ k, ∑ l, b i j k l •
      (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => ∑ k, ∑ l, b i j k l * mono j.val l.val i.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun k l => b j i k l * mono i.val l.val j.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← e i j k l]
    unfold mono; ring
  rw [repr]
  refine M.sum_mem fun i _ => M.sum_mem fun j _ => M.sum_mem fun k _ => M.sum_mem fun l _ => ?_
  by_cases z : J i j k l = 0
  · simp [b,z]
  exact M.smul_mem _ (ok i j k l z)


lemma Fits.pairs (F : Fits D J) (M : Submodule K (Func K))
    (ok : ∀ i j k l, J i j k l ≠ 0 →
      mono i.val k.val j.val l.val + mono j.val l.val i.val k.val ∈ M) :
    eval J ∈ M := pairs_of_alt F.alt M ok

#print axioms Fits.pairs
end
end Harborth.EvenStage.OddTwo
