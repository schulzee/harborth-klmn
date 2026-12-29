import AllEvenThreeAxisReduction

/- Application §1 and §10. Good l m n w means some good drawing has w crossings.
   The geometric and kernel hypotheses are parameters, never global axioms. -/
namespace Harborth.Chain
open Harborth.MainConjecture

abbrev Triple (α : Type) := ℕ → ℕ → ℕ → α
def B (Good : Triple (ℕ → Prop)) (l m n : ℕ) := ∀ w, Good l m n w → H l m n ≤ w
abbrev O (n : ℕ) := n % 2 = 1
abbrev E (n : ℕ) := 0 < n ∧ n % 2 = 0

structure Model (G : Triple (ℕ → Prop)) (I : Triple Prop) : Prop where
  swap : ∀ {l m n w}, G l m n w → G m l n w
  rev : ∀ {l m n w}, G l m n w → G n m l w
  restrict : ∀ {l m n w}, E l → E m → E n → G l m n w →
    ∃ S : IndepPairCrossingSystem l m n, S.total = w ∧
      (∀ u, G (l-1) m n (S.delA u)) ∧ (∀ v, G l (m-1) n (S.delB v)) ∧
      (∀ t, G l m (n-1) (S.delC t))
  symI : ∀ {x y z}, O x → E y → O z → I x y z → I z y x
  a : ∀ {x y z}, O x → E y → O z → I x y z → B G x y z
  b : ∀ {x y z}, O x → E y → E z → I x z (y-1) → I x y (z-1) → B G x y z
  c : ∀ {x y z}, O x → O y → O z → 3 ≤ z → I x (z-1) y → B G x y z

variable {G : Triple (ℕ → Prop)} {I : Triple Prop} (M : Model G I)
include M

theorem s {l m n} (p : B G l m n) : B G m l n := by
  intro w h
  rw [H_comm_12]
  exact p w (M.swap h)

theorem r {l m n} (p : B G l m n) : B G n m l := by
  intro w h
  rw [H_comm_13]
  exact p w (M.rev h)

theorem t {l m n} (p : B G l m n) : B G l n m := s M (r M (s M p))

theorem d {l m n} (hl : E l) (hm : E m) (hn : E n)
    (p : B G (l-1) m n) (q : B G l (m-1) n) (u : B G l m (n-1)) : B G l m n := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 1 ≤ a ∧ l = 2*a := ⟨l/2, by omega, by omega⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 1 ≤ b ∧ m = 2*b := ⟨m/2, by omega, by omega⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 1 ≤ c ∧ n = 2*c := ⟨n/2, by omega, by omega⟩
  intro w h
  obtain ⟨S, rfl, A, D, C⟩ := M.restrict hl hm hn h
  exact all_even_three_axis_reduction ha hb hc S (fun i => p _ (A i))
    (fun i => q _ (D i)) (fun i => u _ (C i))

abbrev AllI (I : Triple Prop) := ∀ x y z, O x → E y → O z → I x y z

theorem parity (h : AllI I) {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    B G l m n := by
  have one {x y z} (a : O x) (b : E y) (c : E z) : B G x y z :=
    M.b a b c (h _ _ _ a c (by omega)) (h _ _ _ a b (by omega))
  have two {x y z} (a : O x) (b : E y) (c : O z) : B G x y z :=
    M.a a b c (h _ _ _ a b c)
  have three {x y z} (a : O x) (b : O y) (c : O z) (e : 3 ≤ z) : B G x y z :=
    M.c a b c e (h _ _ _ a (by constructor <;> omega) b)
  rcases show O l ∨ E l by unfold E O; omega with a | a <;>
    rcases show O m ∨ E m by unfold E O; omega with b | b <;>
    rcases show O n ∨ E n by unfold E O; omega with c | c
  · by_cases z : 3 ≤ n
    · exact three a b c z
    by_cases y : 3 ≤ m
    · exact t M (three a c b y)
    by_cases x : 3 ≤ l
    · exact r M (three c b a x)
    obtain rfl : l = 1 := by omega
    obtain rfl : m = 1 := by omega
    obtain rfl : n = 1 := by omega
    exact fun w _ => Nat.zero_le w
  · exact t M (two a c b)
  · exact two a b c
  · exact one a b c
  · exact s M (two b a c)
  · exact s M (one b a c)
  · exact r M (one c b a)
  · exact d M a b c (one (by omega) b c) (s M (one (by omega) a c))
      (r M (one (by omega) b a))

#print axioms parity

/-- The three grid results, plus the earlier small cases. -/
structure Inputs (G : Triple (ℕ → Prop)) (I : Triple Prop) : Prop where
  small : ∀ {x y z}, 0 < x → 0 < y → 0 < z → x ≤ 7 → B G x y z
  seven : ∀ {e o}, E e → 6 ≤ e → O o → 3 ≤ o → I 7 e o
  eight : ∀ {o}, O o → 3 ≤ o → I 11 8 o
  ten : ∀ {o}, O o → 3 ≤ o → I 9 10 o
  twelve : ∀ {o}, O o → I 9 12 o

variable (P : Inputs G I)
include P

theorem eightFamilies {n : ℕ} (hn : 0 < n) : B G 8 11 n ∧ B G 8 12 n := by
  by_cases small : n ≤ 7
  · exact ⟨r M (P.small hn (by decide) (by decide) small),
           r M (P.small hn (by decide) (by decide) small)⟩
  have odd12 {k} (o : O k) (hk : 3 ≤ k) : B G 8 12 k :=
    r M (M.b o (by decide) (by decide)
      (M.symI (by decide) (by decide) o (P.eight o hk))
      (M.symI (by decide) (by decide) o (P.seven (by decide) (by decide) o hk)))
  rcases show O n ∨ E n by unfold O E; omega with o | e
  · exact ⟨s M (M.a (by decide) (by decide) o (P.eight o (by omega))), odd12 o (by omega)⟩
  have p : B G 8 11 n := s M (M.b (by decide) (by decide) e
    (M.symI (by decide) e (by decide) (P.seven e (by omega) (by decide) (by decide)))
    (P.eight (by omega) (by omega)))
  exact ⟨p, d M (by decide) (by decide) e (P.small (by decide) (by decide) hn (by decide))
    p (odd12 (by omega) (by omega))⟩

theorem oddFamilies {n} (o : O n) :
    B G 9 10 n ∧ B G 9 11 n ∧ B G 10 10 n ∧ B G 9 12 n ∧ B G 9 13 n := by
  refine ⟨?_, ?_, ?_, M.a (by decide) (by decide) o (P.twelve o),
    t M (M.c (by decide) o (by decide) (by decide) (P.twelve o))⟩
  all_goals by_cases hn : 3 ≤ n
  · exact M.a (by decide) (by decide) o (P.ten o hn)
  · exact r M (P.small (by omega) (by decide) (by decide) (by omega))
  · exact t M (M.c (by decide) o (by decide) (by decide) (P.ten o hn))
  · exact r M (P.small (by omega) (by decide) (by decide) (by omega))
  · have i := M.symI (by decide) (by decide) o (P.ten o hn)
    exact r M (M.b o (by decide) (by decide) i i)
  · exact r M (P.small (by omega) (by decide) (by decide) (by omega))

theorem finiteCases :
    B G 9 9 10 ∧ B G 9 10 10 ∧ B G 10 10 10 ∧ B G 9 9 12 ∧
    B G 9 10 12 ∧ B G 10 10 12 ∧ B G 9 12 12 := by
  have p : B G 9 10 10 := M.b (by decide) (by decide) (by decide)
    (P.ten (by decide) (by decide)) (P.ten (by decide) (by decide))
  have q : B G 9 10 12 := M.b (by decide) (by decide) (by decide)
    (P.twelve (by decide)) (P.ten (by decide) (by decide))
  exact ⟨t M (oddFamilies M P (n := 9) (by decide)).1, p,
    d M (by decide) (by decide) (by decide) p (s M p) (r M p),
    t M (oddFamilies M P (n := 9) (by decide)).2.2.2.1, q,
    d M (by decide) (by decide) (by decide) q (s M q)
      (oddFamilies M P (n := 11) (by decide)).2.2.1,
    M.b (by decide) (by decide) (by decide) (P.twelve (by decide)) (P.twelve (by decide))⟩

omit M P in
theorem targets : H 9 9 10 = 3136 ∧ H 9 10 10 = 3640 ∧ H 10 10 10 = 4200 ∧
    H 9 9 12 = 4144 ∧ H 9 10 12 = 4790 ∧ H 10 10 12 = 5500 ∧ H 9 12 12 = 6252 := by decide

#print axioms eightFamilies
#print axioms oddFamilies
#print axioms finiteCases
#print axioms targets

/-- Prior families used for the 31-vertex census. -/
structure Earlier (G : Triple (ℕ → Prop)) : Prop where
  eight : ∀ {m n}, 8 ≤ m → m ≤ 10 → m ≤ n → B G 8 m n
  nine : ∀ {n}, O n → B G 9 9 n

theorem census (Q : Earlier G) {x y z} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (size : x+y+z ≤ 31) : B G x y z := by
  have sorted {l m n} (a : 0 < l) (b : l ≤ m) (c : m ≤ n) (f : l+m+n ≤ 31) :
      B G l m n := by
    by_cases h : l ≤ 7
    · exact P.small a (by omega) (by omega) h
    by_cases e : l = 8
    · subst l
      rcases show m ≤ 10 ∨ m = 11 ∨ m = 12 by omega with u | rfl | rfl
      · exact Q.eight b u c
      · exact (eightFamilies M P (n := n) (by omega)).1
      · exact (eightFamilies M P (n := n) (by omega)).2
    obtain ⟨p,q,u,v,w,_,_⟩ := finiteCases M P
    rcases show l = 9 ∨ l = 10 by omega with rfl | rfl
    · rcases show m = 9 ∨ m = 10 ∨ m = 11 by omega with rfl | rfl | rfl
      · rcases show O n ∨ n = 10 ∨ n = 12 by unfold O; omega with o | rfl | rfl
        · exact Q.nine o
        · exact p
        · exact v
      · rcases show O n ∨ n = 10 ∨ n = 12 by unfold O; omega with o | rfl | rfl
        · exact (oddFamilies M P o).1
        · exact q
        · exact w
      · exact (oddFamilies M P (n := n) (by omega)).2.1
    · obtain rfl : m = 10 := by omega
      rcases show n = 10 ∨ O n by unfold O; omega with rfl | o
      · exact u
      · exact (oddFamilies M P o).2.2.1
  rcases le_total x y with a | a
  · rcases le_total y z with b | b
    · exact sorted hx a b size
    rcases le_total x z with c | c
    · exact t M (sorted hx c b (by omega))
    · exact t M (s M (sorted hz c a (by omega)))
  · rcases le_total x z with b | b
    · exact s M (sorted hy a b (by omega))
    rcases le_total y z with c | c
    · exact s M (t M (sorted hy c b (by omega)))
    · exact r M (sorted hz c a (by omega))

/-- Normalization at an ordinary minimizer, class inclusion and a straight upper bound. -/
structure Drawings (G : Triple (ℕ → Prop)) (cr rect : Triple ℕ) : Prop where
  normalize : ∀ {l m n}, 0 < l → 0 < m → 0 < n → ∃ w, G l m n w ∧ w ≤ cr l m n
  inclusion : ∀ {l m n}, 0 < l → 0 < m → 0 < n → cr l m n ≤ rect l m n
  upper : ∀ {l m n}, 0 < l → 0 < m → 0 < n → rect l m n ≤ H l m n

variable {cr rect : Triple ℕ}
omit M P in
theorem exactOfBound (D : Drawings G cr rect) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (p : B G l m n) :
    cr l m n = H l m n ∧ rect l m n = H l m n := by
  obtain ⟨w, g, le⟩ := D.normalize a b c
  have h := p w g
  have i := D.inclusion a b c
  have u := D.upper a b c
  omega

omit P in
theorem allSizes (D : Drawings G cr rect) (h : AllI I) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) :
    cr l m n = H l m n ∧ rect l m n = H l m n :=
  exactOfBound D a b c (parity M h a b c)

theorem through31 (D : Drawings G cr rect) (Q : Earlier G) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (h : l+m+n ≤ 31) :
    cr l m n = H l m n ∧ rect l m n = H l m n :=
  exactOfBound D a b c (census M P Q a b c h)

#print axioms allSizes
#print axioms through31
end Harborth.Chain
