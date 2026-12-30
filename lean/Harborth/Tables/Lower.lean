import Harborth.SmallSizes.EvenNarrow
import Harborth.Tables.Bipartite
import Harborth.SmallSizes.Singleton

/-!
# The lower bound for all tables and all sizes
Every table with (B1) on `K_{l,m,n}` has at least `H l m n` crossings (`tableLower`, `Table.lower`).
Two parts have the same parity; they become the grid. Empty parts and parts of size one, two and
three are included. Paper: Main Theorem `thm:main`, Sections `sec:grid1` and `sec:small`.
-/

/-! ### AllSizes -/
section
namespace Harborth
open Formula Chains.Pencil
open OddGrid (fullCount)

/-- The table interface of the independent odd crossing theorem. -/
def TableLower : Prop := ∀ l m n : ℕ, ∀ B : Strip.B1 (ZMod 2) l m n,
  H l m n ≤ fullCount B

namespace Tables
open Straight Upper Cycles Chains Harborth.Tables
open scoped Classical
noncomputable section
variable {l m n a b c : ℕ}
abbrev Bits (l m n : ℕ) := Strip.B1 Common.F l m n

theorem flipCycle (F : Flip l m n a b c) {x : Edge a b c → Common.F}
    (h : cycle PL.first PL.lastV x) :
    cycle PL.first PL.lastV (x ∘ F.p.symm) := by
  intro w
  obtain ⟨v,rfl⟩ := F.v.surjective w
  rw [← Equiv.sum_comp F.p, ← Equiv.sum_comp F.p (fun e =>
    if PL.lastV e = F.v v then (x ∘ F.p.symm) e else 0)]
  simpa only [PL.first,PL.lastV,F.left,F.right,Equiv.apply_eq_iff_eq,
    Function.comp_apply,Equiv.symm_apply_apply,add_comm] using h v

def flipTable (F : Flip l m n a b c) (B : Bits l m n) : Bits a b c where
  bit e d := B.bit (F.p e) (F.p d)
  diag e := B.diag _
  adj e d ne ns := B.adj _ _ (F.p.injective.ne ne) (mt (F.separate e d).mp ns)
  disjoint e d sep := B.disjoint _ _ ((F.separate e d).mpr sep)
  products := by
    intro x y hx hy
    refine Eq.trans ?_ (B.products _ _ (flipCycle F hx) (flipCycle F hy))
    refine Fintype.sum_equiv F.p _ _ fun e => Fintype.sum_equiv F.p _ _ fun d => ?_
    simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem flipCount (F : Flip l m n a b c) (B : Bits l m n) :
    fullCount (flipTable F B) = fullCount B := by
  unfold fullCount
  congr 1
  refine Fintype.sum_equiv F.p _ _ fun e => Fintype.sum_equiv F.p _ _ fun d => ?_
  simp only [flipTable,F.separate]
  rfl

abbrev Bound (l m n : ℕ) := ∀ B : Bits l m n, H l m n ≤ fullCount B

theorem swap (h : Bound m l n) : Bound l m n := by
  intro B
  rw [H_comm_12,← flipCount (swapFlip l m n) B]
  exact h _

theorem rotate (h : Bound m n l) : Bound l m n := by
  intro B
  rw [H_comm_13,H_comm_12,← b1Rot_fullCount B]
  exact h _

theorem evenPair (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 0 < n) :
    Bound (2*a) (2*b) n := by
  by_cases left : a = 1
  · subst a
    exact swap (EvenGrid.narrow_table hb hn)
  by_cases right : b = 1
  · subst b
    exact EvenGrid.narrow_table ha hn
  exact two_even_B1 (by omega) (by omega) hn

theorem singletons : Bound 1 1 n := by
  intro B
  simp [H,z]

theorem oddPairWithOne (hn : 0 < n) : Bound 1 (2*b+1) n := by
  by_cases h : b = 0
  · subst b
    exact singletons
  by_cases one : n = 1
  · subst n
    exact rotate (rotate singletons)
  rcases Nat.even_or_odd n with ⟨c,e⟩|⟨c,rfl⟩
  · rw [show n = 2*c by omega]
    exact fun B => OddPairs.singleton_table (a:=0) (h:=b) (d:=c) B rfl (by omega) (by omega)
  exact rotate (three_odd_B1Pos (by omega) (by omega) (d:=0))

theorem oddPair (hn : 0 < n) : Bound (2*a+1) (2*b+1) n := by
  by_cases left : a = 0
  · subst a
    exact oddPairWithOne hn
  by_cases right : b = 0
  · subst b
    exact swap (oddPairWithOne hn)
  rcases Nat.even_or_odd n with ⟨c,e⟩|⟨c,rfl⟩
  · rw [show n = 2*c by omega]
    exact two_odd_even_B1Pos (by omega) (by omega) (by omega)
  exact three_odd_B1Pos (by omega) (by omega)

theorem sameParity (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (same : l % 2 = m % 2) : Bound l m n := by
  by_cases e : l % 2 = 0
  · obtain ⟨a,rfl⟩ : ∃ a, l = 2*a := ⟨l/2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, m = 2*b := ⟨m/2,by omega⟩
    exact evenPair (by omega) (by omega) hn
  obtain ⟨a,rfl⟩ : ∃ a, l = 2*a+1 := ⟨l/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, m = 2*b+1 := ⟨m/2,by omega⟩
  exact oddPair hn

theorem emptyPart : Bound 0 m n := tripB1_lower_small_merge (.inl rfl)

end
end Tables

open Tables in
theorem tableLower : TableLower := by
  intro l m n
  by_cases hl : l = 0
  · subst l
    exact emptyPart
  by_cases hm : m = 0
  · subst m
    exact rotate emptyPart
  by_cases hn : n = 0
  · subst n
    exact rotate (rotate emptyPart)
  by_cases lm : l % 2 = m % 2
  · exact sameParity (by omega) (by omega) (by omega) lm
  by_cases mn : m % 2 = n % 2
  · exact rotate (sameParity (by omega) (by omega) (by omega) mn)
  exact rotate (rotate (sameParity (by omega) (by omega) (by omega) (by omega)))

end Harborth
end

/-! ### Statement -/
section
namespace Harborth
open Chains.Pencil
variable {l m n : ℕ}

/-- A table in the form that the algebraic part uses. -/
def Table.toB1 (B : Table l m n) : Strip.B1 (ZMod 2) l m n where
  bit := B.bit
  diag := B.diag
  adj := B.adj
  disjoint := B.symm
  products x y hx hy := by
    have cast : ∀ z : ZMod 2, ZMod.castHom (dvd_refl 2) (ZMod 2) z = z := by decide
    simp only [cast]
    exact B.cycles x y hx hy

/-- Every table with (B1) has at least `H l m n` crossings. -/
theorem Table.lower (B : Table l m n) : H l m n ≤ B.crossings :=
  tableLower l m n B.toB1

end Harborth
end
