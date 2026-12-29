import TenSecondCyclic
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}

lemma low_first (f : Fits (D.along (root r t)) J) (ng : NoG J)
    (p q k l : ℕ) (hp : p ≤ 2) (hq : q ≤ 3) (hk : k ≤ 4) (hl : l ≤ 4) :
    E (D.along (root r t)) J p q k l = 0 := by
  let A := D.along (root r t)
  have small (a b : ℕ) (ha : a ≤ 2) : E A J p q a b = 0 := by
    apply cyclicE D r t _ _ _ _ hp
    intro i j u v z
    have ne := mt (ng i j u v) z
    have := i.isLt
    have := u.isLt
    omega
  have step (c a b : ℕ) (hc : c ≤ 2) (ha : a+c ≤ 4) (hb : b ≤ 4+c) :
      E A J p q (a+1) b + E A J p q a (b+1) = 0 := by
    rw [← f.keys c hc p q a b (by omega) (by omega) ha hb]
    simp only [E,← map_add]
    change A.quad A.lift _ = A.quad A.lift _
    congr 1
    funext u s v y
    simp only [Pi.add_apply,pow_succ]; ring
  have three (b : ℕ) (hb : b ≤ 5) : E A J p q 3 b = 0 := by
    simpa only [small 2 (b+1) (by decide),add_zero] using step 1 2 b (by decide) (by decide) hb
  rcases show k ≤ 2 ∨ k = 3 ∨ k = 4 by omega with h|rfl|rfl
  · exact small _ _ h
  · exact three l (by omega)
  · have e := step 0 3 l (by decide) (by decide) hl
    rw [three (l+1) (by omega),add_zero] at e
    exact e

lemma second_low (cap : NextCap B) (div : Divided J B)
    (fst : FirstTests (D.along (root r t)) J) : Low (D.along (root r t)) B := by
  intro p q k l hp hq hk hl
  have small (a b : ℕ) (ha : a ≤ 3) : E (D.along (root r t)) B p q a b = 0 := by
    apply cyclicE D r t _ _ _ _ hp
    intro i j u v z
    have := cap i j u v z
    omega
  by_cases h : k ≤ 3
  · exact small k l h
  have e := fst p q 3 l (by decide) hl (by omega)
  rw [shiftE _ div,small 3 _ (by decide),add_zero] at e
  rw [show k = 4 by omega]
  exact e

#print axioms low_first
#print axioms second_low
end
end Harborth.EvenStage.Ten
