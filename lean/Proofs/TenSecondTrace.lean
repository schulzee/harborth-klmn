import TenSecondLow
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (r : Row) (t : Col) {J B : Arr K}
variable [CharP K 2]

def ZeroRows (J : Arr K) := ∀ a u v, eval J u (D.x a) v (D.x a) = 0

def pairTerm (J : Arr K) (p q k l : ℕ) : Func K :=
  fun u s v y => eval J u s v y * s^k * y^l * (u^p*v^q + u^q*v^p)

lemma pair_zero {adj : Adjacency D.matrix} (tr : Data.RowTrace (a:=4) (d:=5) D adj (eval J))
    (z : ZeroRows D J) (p q k l : ℕ) (hp : p ≤ 5) (hq : q ≤ 4) (hk : k ≤ 4) (hl : l ≤ 4) :
    D.quad D.lift (pairTerm J p q k l) = 0 := by
  unfold pairTerm
  rw [← tr (fun _ _ _ => 0) (by intro b u v; rw [z b u v,mul_zero]) p q k l hp (by omega) hk hl]
  simp [Z,response]

lemma equalE {adj : Adjacency D.matrix} (tr : Data.RowTrace (a:=4) (d:=5) D adj (eval J))
    (z : ZeroRows D J) (p k l : ℕ) (hp : p ≤ 4) (hk : k ≤ 4) (hl : l ≤ 4) :
    E D J p p k l = 0 := by
  rw [← pair_zero D tr z (p+1) p k l (by omega) hp hk hl]
  unfold E
  congr 1
  funext u s v y
  unfold pairTerm; ring

lemma threeE {adj : Adjacency D.matrix} (tr : Data.RowTrace (a:=4) (d:=5) D adj (eval J))
    (z : ZeroRows D J) (q k l : ℕ) (hq : q ≤ 2) (hk : k ≤ 4) (hl : l ≤ 4) :
    E D J 3 q k l = E D J q 3 k l := by
  apply CharTwo.add_eq_zero.mp
  have h : D.quad D.lift (pairTerm J 4 q k l) + D.quad D.lift (pairTerm J 3 (q+1) k l) = 0 := by
    rw [pair_zero D tr z _ _ _ _ (by decide) (by omega) hk hl,
      pair_zero D tr z _ _ _ _ (by decide) (by omega) hk hl,zero_add]
  rw [← h]
  simp only [E,← map_add]
  congr 1
  funext u s v y
  simp only [pairTerm,Pi.add_apply,pow_succ]
  ring

#print axioms threeE
#print axioms equalE
end
end Harborth.EvenStage.Ten
