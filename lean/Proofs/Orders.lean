import Public

namespace Harborth.Chain

/-- pole x e o L records the existence of an obstruction of order L on the
    indicated sizes, before taking any quotients or changing orientation.
    These fields are exactly the inputs to the case split, not their proofs. -/
structure OrderFacts (I P : Triple Prop) where
  -- P denotes a nonzero grid witness, indexed by rows, columns and gap.
  pole : Triple (ℕ → Prop)
  one : ∀ {e o}, E e → O o → I 1 e o
  three : ∀ {e o}, E e → O o → 3 ≤ o → I 3 e o
  four : ∀ {x o}, O x → 5 ≤ x → O o → 3 ≤ o → I x 4 o
  gap : ∀ {x e o}, O x → E e → O o → 5 ≤ x → 6 ≤ e → 3 ≤ o → ¬I x e o →
    ∃ L, pole x e o L ∧ 2 ≤ L ∧ 2*L+1 ≤ o ∧ 2*L+3 ≤ x ∧ 2*L+2 ≤ e
  boundary : ∀ {x e o}, x = 7 ∨ e = 6 → ¬ pole x e o 2
  incidence : ∀ {e o}, e = 8 ∨ e = 10 → ¬ pole 9 e o 3
  cubic : ∀ {o}, ¬ pole 11 8 o 3
  extract : ∀ {x e o}, (x = 9 ∧ e = 8 ∨ x = 11 ∧ e = 8 ∨ x = 9 ∧ e = 10) →
    pole x e o 2 → ∃ g, (g = 1 ∨ g = 2) ∧ P x e g
  eight : ∀ {x g}, x = 9 ∨ x = 11 → g = 1 ∨ g = 2 → ¬ P x 8 g
  ten : ∀ {g}, g = 1 ∨ g = 2 → ¬ P 9 10 g

variable {G : Triple (ℕ → Prop)} {I P : Triple Prop} (M : Model G I) (F : OrderFacts I P)
include M F

theorem catalog : Catalog I := by
  have close {x e o} (a : O x) (b : E e) (c : O o) (d : 4 ≤ e)
      (target : x = 5 ∨ x = 7 ∨ e = 6 ∨
        (x = 9 ∧ e = 8 ∨ x = 11 ∧ e = 8 ∨ x = 9 ∧ e = 10)) : I x e o := by
    by_cases i : x = 1
    · subst x; exact F.one b c
    by_cases j : o = 1
    · subst o; exact M.symI (by decide) b a (F.one b a)
    by_cases k : x = 3
    · subst x; exact F.three b c (by omega)
    by_cases l : e = 4
    · subst e; exact F.four a (by omega) c (by omega)
    by_contra bad
    obtain ⟨L,p,h1,h2,h3,h4⟩ := F.gap a b c (by omega) (by omega) (by omega) bad
    by_cases boundary : x = 7 ∨ e = 6
    · obtain rfl : L = 2 := by omega
      exact F.boundary boundary p
    have cases : x = 9 ∧ e = 8 ∨ x = 11 ∧ e = 8 ∨ x = 9 ∧ e = 10 := by omega
    rcases show L = 2 ∨ L = 3 by omega with rfl | rfl
    · obtain ⟨g,hg,test⟩ := F.extract cases p
      rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact F.eight (by decide) hg test
      · exact F.eight (by decide) hg test
      · exact F.ten hg test
    · rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact F.incidence (by decide) p
      · exact F.cubic p
      · exact F.incidence (by decide) p
  constructor
  · exact fun he h o => close (by decide) he o h (by omega)
  · exact fun he h o => close (by decide) he o h (by omega)
  · exact fun x y => close x (by decide) y (by decide) (by omega)
  · exact fun hr o => close (by omega) (by decide) o (by decide) (by omega)
  · exact fun o => close (by decide) (by decide) o (by decide) (by omega)

def Published (l m n : ℕ) : Prop :=
  l = 5 ∨ l = 6 ∨ l = 7 ∨ (l = 8 ∧ 8 ≤ m ∧ m ≤ 12) ∨
  (l = 9 ∧ 9 ≤ m ∧ m ≤ 11 ∧ O n) ∨ (l = 10 ∧ m = 10 ∧ (O n ∨ n = 10))

theorem publicFamilies {cr rect : Triple ℕ} (D : Drawings G cr rect) (A : Base G)
    {l m n} (a : 0 < l) (b : 0 < m) (c : 0 < n) (h : Published l m n) :
    cr l m n = Harborth.MainConjecture.H l m n ∧ rect l m n = Harborth.MainConjecture.H l m n := by
  have C := catalog M F
  apply exactOfBound D a b c
  rcases h with rfl | rfl | rfl | ⟨rfl,u,v⟩ | ⟨rfl,u,v,o⟩ | ⟨rfl,rfl,o|rfl⟩
  · exact five M C A b c
  · exact six M C A b c
  · exact seven M C A b c
  · exact eight M C A u v c
  · obtain ⟨p,q,r',_⟩ := last M C o
    rcases show m = 9 ∨ m = 10 ∨ m = 11 by omega with rfl | rfl | rfl
    · exact p
    · exact q
    · exact r'
  · exact (last M C o).2.2.2
  · exact tenCube M C

#print axioms catalog
#print axioms publicFamilies
end Harborth.Chain
