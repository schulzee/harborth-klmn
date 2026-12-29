import BaseReduction
import BaseCycle
import Orders

namespace Harborth.BasePaper
open Harborth.Chain Harborth.MainConjecture
variable {G : Triple (ℕ → Prop)} {I : Triple Prop}

/-- Remaining small-case polynomial assertions, in the order of the grid. -/
structure Small (I : Triple Prop) : Prop where
  one : ∀ {e o}, E e → O o → I 1 e o
  three : ∀ {e o}, E e → O o → 3 ≤ o → I 3 e o
  four : ∀ {x o}, O x → 5 ≤ x → O o → 3 ≤ o → I x 4 o

theorem lowOdd (M : Model G I) (S : Small I) {x e o} (a : O x) (b : E e) (c : O o)
    (u : x ≤ 3) : I x e o := by
  by_cases h : x = 1
  · subst x; exact S.one b c
  obtain rfl : x = 3 := by omega
  by_cases g : o = 1
  · subst o; exact M.symI (by decide) b a (S.one b a)
  exact S.three b c (by omega)

theorem colFour (M : Model G I) (S : Small I) {x o} (a : O x) (b : O o) : I x 4 o := by
  by_cases h : x ≤ 3
  · exact lowOdd M S a (by decide) b h
  by_cases j : o ≤ 3
  · exact M.symI b (by decide) a (lowOdd M S b (by decide) a j)
  exact S.four a (by omega) b (by omega)

theorem oddRow (M : Model G I) (S : Small I) {l m n} (o : O l) (u : l ≤ 3)
    (a : 0 < m) (b : 0 < n) : B G l m n := by
  have all {e x} (he : E e) (hx : O x) := lowOdd M S o he hx u
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · by_cases j : 3 ≤ n
    · exact M.c o x y j (all (by constructor <;> omega) x)
    by_cases i : 3 ≤ m
    · exact t M (M.c o y x i (all (by constructor <;> omega) y))
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    rcases show l = 1 ∨ l = 3 by omega with rfl | rfl
    · exact fun w _ => Nat.zero_le w
    · exact fun w _ => Nat.zero_le w
  · exact t M (M.a o y x (all y x))
  · exact M.a o x y (all x y)
  · exact M.b o x y (all y (by omega)) (all x (by omega))

theorem fourRow (M : Model G I) (S : Small I) {m n} (a : 0 < m) (b : 0 < n) :
    B G 4 m n := by
  have mixed {x e} (o : O x) (p : E e) : B G 4 x e :=
    s M (M.b o (by decide) p (M.symI (by decide) p o
      (lowOdd M S (by decide) p o (by decide))) (colFour M S o (by omega)))
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact s M (M.a x (by decide) y (colFour M S x y))
  · exact mixed x y
  · exact t M (mixed y x)
  · exact d M (by decide) x y (oddRow M S (by decide) (by decide) a b)
      (mixed (by omega) y) (t M (mixed (by omega) x))

/-- Build the base input for the size 5–7 paper. Only the part of size
two uses an external graph lower bound (Appendix A). -/
theorem base (M : Model G I) (S : Small I)
    (two : ∀ {m n}, 0 < m → 0 < n → B G 2 m n) : Base G := by
  constructor
  · intro x y z a b c h
    rcases show (O x ∧ x ≤ 3) ∨ x = 2 ∨ x = 4 by unfold O; omega with ⟨o,u⟩ | rfl | rfl
    · exact oddRow M S o u b c
    · exact two b c
    · exact fourRow M S b c
  · intro x y a b
    exact r M (M.c b a (by decide) (by decide) (colFour M S b a))

theorem main {cr rect : Triple ℕ} (D : Geometry G I) (S : Small I)
    (draw : Drawings G cr rect) {l m n} (a : 0 < l) (b : 0 < m) (c : 0 < n)
    (size : l = 1 ∨ l = 3 ∨ l = 4 ∨ (l = 5 ∧ O m ∧ O n)) :
    cr l m n = H l m n ∧ rect l m n = H l m n := by
  apply exactOfBound draw a b c
  have M := D.model
  rcases size with rfl | rfl | rfl | ⟨rfl,x,y⟩
  · exact oddRow M S (by decide) (by decide) b c
  · exact oddRow M S (by decide) (by decide) b c
  · exact fourRow M S b c
  · exact r M (M.c y x (by decide) (by decide) (colFour M S y x))

/-- Remaining order inputs to §7, excluding the already available d=2 case. -/
def FiveTests (I : Triple Prop) :=
  ∀ {e o}, E e → 6 ≤ e → e ≤ 10 → O o → 3 ≤ o → I 5 e o

theorem fiveTests (M : Model G I) (S : Small I) (tests : FiveTests I)
    {e o} (he : E e) (low : 4 ≤ e) (up : e ≤ 10) (ho : O o) : I 5 e o := by
  by_cases a : o = 1
  · subst o; exact M.symI ho he (by decide) (S.one he (by decide))
  by_cases j : e = 4
  · subst e; exact colFour M S (by decide) ho
  exact tests he (by omega) up ho (by omega)

theorem evenPair (M : Model G I) (S : Small I) (tests : FiveTests I)
    (two : ∀ {m n}, 0 < m → 0 < n → B G 2 m n)
    {m n} (a : E m) (b : E n) (u : m ≤ 10) (v : n ≤ 10) : B G 5 m n := by
  by_cases i : m = 2
  · subst m; exact s M (two (by decide) b.1)
  by_cases j : n = 2
  · subst n; exact r M (two a.1 (by decide))
  exact M.b (by decide) a b (fiveTests M S tests b (by omega) v (by omega))
    (fiveTests M S tests a (by omega) u (by omega))

theorem cubeSix {cr rect : Triple ℕ} (D : Geometry G I)
    (draw : Drawings G cr rect) (test : I 5 6 5) :
    cr 6 6 6 = 432 ∧ rect 6 6 6 = 432 := by
  have M := D.model
  have h : B G 5 6 6 := M.b (by decide) (by decide) (by decide) test test
  exact exactOfBound draw (by decide : 0 < 6) (by decide : 0 < 6) (by decide : 0 < 6)
    (d M (by decide) (by decide) (by decide) h (s M h) (r M h))

theorem larger {cr rect : Triple ℕ} {P : Triple Prop} (D : Geometry G I) (F : OrderFacts I P)
    (draw : Drawings G cr rect) (two : ∀ {m n}, 0 < m → 0 < n → B G 2 m n)
    {l m n} (a : 0 < l) (b : 0 < m) (c : 0 < n) (size : Published l m n) :
    cr l m n = H l m n ∧ rect l m n = H l m n :=
  publicFamilies D.model F draw (base D.model ⟨F.one,F.three,F.four⟩ two) a b c size

theorem smallFive {cr rect : Triple ℕ} (D : Geometry G I) (S : Small I)
    (draw : Drawings G cr rect) (tests : FiveTests I)
    (two : ∀ {m n}, 0 < m → 0 < n → B G 2 m n)
    {m n} (a : E m) (u : m ≤ 10) (b : 0 < n) (v : O n ∨ n ≤ 10) :
    cr 5 m n = H 5 m n ∧ rect 5 m n = H 5 m n := by
  apply exactOfBound draw (by decide) a.1 b
  have M := D.model
  by_cases i : m = 2
  · subst m; exact s M (two (by decide) b)
  rcases show O n ∨ E n by unfold O E; omega with o | e
  · exact M.a (by decide) a o (fiveTests M S tests a (by omega) u o)
  exact evenPair M S tests two a e u (by omega)

#print axioms smallFive
#print axioms main
#print axioms evenPair
#print axioms cubeSix
#print axioms larger
end Harborth.BasePaper
