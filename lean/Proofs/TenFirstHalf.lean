import TenFirstEdges
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

variable [CharP K 2] {adj : Adjacency D.matrix}
  (F : Fits D J) (hp : Path P) (hl : D.lift = lift D.matrix P)
  (row : Data.ColumnTrace (m:=4) (n:=5) D adj (eval J))
  (zero : ∀ i s y, eval J (D.u i) s (D.u i) y = 0)
include F hp hl row zero

lemma first_diag (q k : ℕ) (a : q < 5) (b : k < 4) : raw D q q k k (eval J) = 0 := by
  by_cases e : k ≤ 1
  · exact transport F hp hl (by omega) (by omega) e (by omega)
  interval_cases k
  · exact raw_two F hp hl row zero (by omega) a (by decide)
  exact raw_three row zero (by omega) a

lemma first_half (div : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (cap : Cap1 B)
    (extra : ∀ p q l : ℕ, p ≤ 2 → q ≤ 5 → l ≤ 4 → raw D p q 2 l (eval J) = 0) :
    Key D B := by
  have h (p q k l : ℕ) (p5 : p ≤ 5) (q5 : q ≤ 5) (pk : p+l ≤ 5)
      (kq : k+q ≤ 5) (kl : k+l ≤ 6) (small : (k ≤ 2 ∧ (l ≥ 3 ∨ q < 5)) ∨ (k=3 ∧ l=3)) :
      raw D p q k l (eval J) = 0 := by
    by_cases lo : k ≤ 1
    · by_cases hi : l ≥ 3
      · exact raw_small D hp hl (eval_box (c:=6) fun i _ _ _ _ => Nat.lt_succ_iff.mp i.isLt)
          (by omega) (by omega)
      exact transport F hp hl p5 (by omega) lo (by omega)
    by_cases h3 : k=3
    · rw [h3,show l=3 by omega]
      exact raw_three row zero p5 (by omega)
    rw [show k=2 by omega]
    by_cases high : l ≥ 3
    · exact extra p q l (by omega) q5 (by omega)
    exact raw_two F hp hl row zero p5 (by omega) (by omega)
  intro i j k l ne
  have e := cap i j k l ne
  have eq : (fun u s v y => (u-v)*eval B u s v y) = eval J := by
    funext u s v y; exact (div _ _ _ _).symm
  rw [functional_mono,functional_mono,eq]
  by_cases a : (k.val ≤ 2 ∧ (l.val ≥ 3 ∨ j.val < 5)) ∨ (k.val=3 ∧ l.val=3)
  · left
    exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) a
  right
  exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end
end Harborth.EvenStage.Ten
