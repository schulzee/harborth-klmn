import Chain

/- Public K567mn v1.1.0 §13. This module does not use the twelve-column result. -/
namespace Harborth.Chain
open Harborth.MainConjecture
variable {G : Triple (ℕ → Prop)} {I : Triple Prop} (M : Model G I)

/-- Corollary 13.1. -/
structure Catalog (I : Triple Prop) : Prop where
  five : ∀ {e o}, E e → 4 ≤ e → O o → I 5 e o
  seven : ∀ {e o}, E e → 4 ≤ e → O o → I 7 e o
  six : ∀ {x y}, O x → O y → I x 6 y
  eight : ∀ {r o}, r = 9 ∨ r = 11 → O o → I r 8 o
  ten : ∀ {o}, O o → I 9 10 o

structure Base (G : Triple (ℕ → Prop)) : Prop where
  low : ∀ {x y z}, 0 < x → 0 < y → 0 < z → x ≤ 4 → B G x y z
  fiveOdd : ∀ {x y}, O x → O y → B G 5 x y

variable (C : Catalog I) (A : Base G)
include M C A

theorem five {m n} (a : 0 < m) (b : 0 < n) : B G 5 m n := by
  by_cases u : m ≤ 4
  · exact s M (A.low a (by decide) b u)
  by_cases v : n ≤ 4
  · exact r M (A.low b a (by decide) v)
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact A.fiveOdd x y
  · exact t M (M.a (by decide) y x (C.five y (by omega) x))
  · exact M.a (by decide) x y (C.five x (by omega) y)
  · exact M.b (by decide) x y (C.five y (by omega) (by omega)) (C.five x (by omega) (by omega))

theorem six {m n} (a : 0 < m) (b : 0 < n) : B G 6 m n := by
  by_cases u : m ≤ 4
  · exact s M (A.low a (by decide) b u)
  by_cases v : n ≤ 4
  · exact r M (A.low b a (by decide) v)
  have mix {o e} (x : O o) (y : E e) (he : 4 ≤ e) : B G 6 o e :=
    s M (M.b x (by decide) y (M.symI (by decide) y x (C.five y he x)) (C.six x (by omega)))
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact s M (M.a x (by decide) y (C.six x y))
  · exact mix x y (by omega)
  · exact t M (mix y x (by omega))
  · exact d M (by decide) x y (five M C A a b) (mix (by omega) y (by omega))
      (t M (mix (by omega) x (by omega)))

theorem seven {m n} (a : 0 < m) (b : 0 < n) : B G 7 m n := by
  by_cases u : m ≤ 4
  · exact s M (A.low a (by decide) b u)
  by_cases v : n ≤ 4
  · exact r M (A.low b a (by decide) v)
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact M.c (by decide) x y (by omega) (C.seven (by constructor <;> omega) (by omega) x)
  · exact t M (M.a (by decide) y x (C.seven y (by omega) x))
  · exact M.a (by decide) x y (C.seven x (by omega) y)
  · exact M.b (by decide) x y (C.seven y (by omega) (by omega)) (C.seven x (by omega) (by omega))

theorem eight {m n} (a : 8 ≤ m) (b : m ≤ 12) (p : 0 < n) : B G 8 m n := by
  by_cases u : n ≤ 4
  · exact r M (A.low p (by omega) (by decide) u)
  have odd {r o} (hr : r = 9 ∨ r = 11) (ho : O o) : B G 8 r o :=
    s M (M.a (by omega) (by decide) ho (C.eight hr ho))
  have mix {r e} (hr : r = 9 ∨ r = 11) (he : E e) (v : 4 ≤ e) : B G 8 r e :=
    s M (M.b (by omega) (by decide) he (M.symI (by decide) he (by omega)
      (C.seven he v (by omega))) (C.eight hr (by omega)))
  have step {k o} (hk : k = 8 ∨ k = 10 ∨ k = 12) (ho : O o) : B G 8 k o := by
    have h : E k := by constructor <;> omega
    apply r M
    apply M.b ho h (by decide)
    · apply M.symI (by omega) (by decide) ho
      rcases hk with rfl | rfl | rfl
      · exact C.seven (by decide) (by decide) ho
      · exact C.eight (by decide) ho
      · exact C.eight (by decide) ho
    · exact M.symI (by decide) h ho (C.seven h (by omega) ho)
  rcases show O n ∨ E n by unfold O E; omega with o | e
  · by_cases h : m = 9 ∨ m = 11
    · exact odd h o
    exact step (by omega) o
  by_cases h : m = 9 ∨ m = 11
  · exact mix h e (by omega)
  refine d M (by decide) (by constructor <;> omega) e (seven M C A (by omega) p) ?_
    (step (by omega) (by omega))
  by_cases k : m = 8
  · subst m
    exact s M (seven M C A (by decide) p)
  exact mix (by omega) e (by omega)

omit A in
theorem last {o} (h : O o) : B G 9 9 o ∧ B G 9 10 o ∧ B G 9 11 o ∧ B G 10 10 o := by
  have i := M.symI (by decide) (by decide) h (C.ten h)
  exact ⟨t M (M.c (by decide) h (by decide) (by decide) (C.eight (by decide) h)),
    M.a (by decide) (by decide) h (C.ten h),
    t M (M.c (by decide) h (by decide) (by decide) (C.ten h)),
    r M (M.b h (by decide) (by decide) i i)⟩

omit A in
theorem tenCube : B G 10 10 10 := by
  have p := (last M C (o := 9) (by decide)).2.2.2
  exact d M (by decide) (by decide) (by decide) (r M p) (t M p) p

#print axioms five
#print axioms six
#print axioms seven
#print axioms eight
#print axioms last
#print axioms tenCube
end Harborth.Chain
