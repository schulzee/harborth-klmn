import TenSquareCut
namespace Harborth.EvenStage.Ten.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1000000

lemma count (Q : Tri K 9) (sym : Tri.Sym Q) (wd : Tri.Width 4 Q)
    (cut : ∀ b : Row, 2 ≤ b.val → Q 3 b = 0)
    (R : ℕ → ℕ → K) (low : ∀ a b, a ≤ 2 → b ≤ 2 → R a b = 0)
    (sw : ∀ a b, a+b ≤ 7 → R a b = R b a) :
    (∑ a, ∑ b, Q a b * R (a.val+1) b.val) =
    (∑ b, Q 3 b * R 4 b.val) + (∑ b, Q 2 b * R 3 b.val) +
      ∑ b, Q 3 b * R 3 (b.val+1) := by
  have eq (a b : Row) : Q a b * R (a.val+1) b.val =
      (if a=3 then Q 3 b * R 4 b.val else 0) +
      (if a=2 then Q 2 b * R 3 b.val else 0) +
      (if b=3 then Q 3 a * R 3 (a.val+1) else 0) := by
    by_cases ha : a=3
    · subst a; simp [cut 3 (by decide)]
    by_cases ha' : a=2
    · subst a; simp [cut 2 (by decide)]
    rw [if_neg ha,if_neg ha',zero_add,zero_add]
    by_cases z : Q a b = 0
    · rw [z,zero_mul]; split
      · next h => subst b; rw [sym 3 a,z,zero_mul]
      · rfl
    have w := wd a b z
    simp only [Fin.ext_iff] at ha ha'
    split
    · next e =>
      subst b; rw [sym a 3,sw _ _ (by omega)]; rfl
    · next e =>
      simp only [Fin.ext_iff] at e
      rw [low _ _ (by omega) (by omega),mul_zero]
  simp only [eq,sum_add_distrib]
  simp [sum_ite_irrel]

end
end Harborth.EvenStage.Ten.Square

