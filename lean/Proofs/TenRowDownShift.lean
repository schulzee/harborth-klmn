import TenRowDownStep

namespace Harborth.EvenStage.Ten.Down
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K} {n : ℕ}

lemma narrow_cyclic (p q k l : ℕ) (hp : p ≤ 3)
    (cap : ∀ i j a b, J i j a b ≠ 0 → i.val ≤ 4 ∧ a.val+k ≤ 7) :
    E (D.along (root r t)) J p q k l = 0 := by
  change D.quad (lift D.matrix (root r t)) (prodE p q k l (eval J)) = 0
  rw [prodE_eval]
  simp only [map_sum,map_smul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases z : J i j a b = 0
  · simp [z]
  have h := cap i j a b z
  rw [prodE_mono,map_add,D.quad_mono,D.quad_mono,Data.prodTest,Data.prodTest,
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),zero_add,smul_zero]

lemma small_first (f : Fits (D.along (root r t)) J) (nar : Narrow 5 J) :
    Small (D.along (root r t)) J := by
  intro p q k l hp hq hk hl
  let A := D.along (root r t)
  have small (a b : ℕ) (ha : a ≤ 2) : E A J p q a b = 0 := by
    apply narrow_cyclic D r t _ _ _ _ hp
    intro i j u v z
    have := nar i j u v z
    omega
  have step (c a b : ℕ) (hc : c ≤ 1) (ha : a+c ≤ 4) (hb : b ≤ 4+c) :
      E A J p q (a+1) b + E A J p q a (b+1) = 0 := by
    rw [← f.keys c (by omega) p q a b (by omega) (by omega) ha hb]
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

lemma small_step (nar : Narrow n B) (hn : n ≤ 4) (div : Divided J B)
    (test : Small (D.along (root r t)) J) : Small (D.along (root r t)) B := by
  intro p q k l hp hq hk hl
  have low (a b : ℕ) (ha : a ≤ 3) : E (D.along (root r t)) B p q a b = 0 := by
    apply narrow_cyclic D r t _ _ _ _ hp
    intro i j u v z
    have := nar i j u v z
    omega
  by_cases h : k ≤ 3
  · exact low k l h
  have e := test p q 3 l hp hq (by decide) hl
  rw [shiftE _ div,low 3 _ (by decide),add_zero] at e
  rw [show k = 4 by omega]
  exact e

lemma firstTests [CharP K 2] {adj : Adjacency D.matrix}
    (tr : Data.RowTrace (a:=4) (d:=5) (D.along (root r t)) adj (eval J))
    (z : ZeroRows D J) (nar : Narrow n J) (test : Small (D.along (root r t)) J) :
    FirstTests (D.along (root r t)) J := by
  intro p q k l hk hl rg
  rcases rg with ⟨hp,hq⟩|⟨rfl,rfl⟩|last
  · exact test p q k l hp hq hk hl
  · exact equalE _ tr z _ _ _ (by decide) hk hl
  apply narrow_cyclic D r t _ _ _ _ (by omega)
  intro i j u v ne
  have := nar i j u v ne
  have := u.isLt
  omega

#print axioms firstTests
end
end Harborth.EvenStage.Ten.Down
