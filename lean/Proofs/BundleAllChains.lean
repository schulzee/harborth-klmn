import EvenTranslateDefs

/-! Card 160, Lemma 2. Remove the identically zero rows and columns.
In either remaining chain its first row and last column bound its length. -/
namespace Harborth.EvenStage.BundleAll
open Finset
variable {n A B : ℕ}

def Lines (G : Fin n → Fin n → Prop) (A B : ℕ) :=
  (∀ i (S : Finset (Fin n)), B < S.card → (∀ j ∈ S, G i j) → ∀ j, G i j) ∧
  (∀ j (S : Finset (Fin n)), A < S.card → (∀ i ∈ S, G i j) → ∀ i, G i j)

structure Sides (n : ℕ) where
  l : Finset (Fin n)
  r : Finset (Fin n)
  dis : Disjoint l r
  pos : Fin n ↪ ℕ

def Sides.size (S : Sides n) := S.l.card + S.r.card

def Sides.before (S : Sides n) (i j : Fin n) :=
  (i ∈ S.l ∧ j ∈ S.l ∨ i ∈ S.r ∧ j ∈ S.r) ∧ S.pos i < S.pos j

lemma chain_bound {G : Fin n → Fin n → Prop} (line : Lines G A B)
    (R C : Finset (Fin n)) (row : ∀ i, i ∈ R ↔ ∀ j, G i j)
    (col : ∀ j, j ∈ C ↔ ∀ i, G i j) (ra : R.card ≤ A) (cb : C.card ≤ B)
    (pos : Fin n ↪ ℕ) (U : Finset (Fin n)) (dis : Disjoint U (R ∪ C))
    (ord : ∀ i ∈ U, ∀ j ∈ U, pos i < pos j → G i j) :
    2*U.card + R.card + C.card ≤ A+B+2 := by
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,card_empty]; omega
  obtain ⟨i,hi,lo⟩ := U.exists_min_image pos h
  obtain ⟨j,hj,up⟩ := U.exists_max_image pos h
  have low : ((U.erase i) ∪ C).card ≤ B := by
    by_contra! b
    apply disjoint_left.mp dis hi
    refine mem_union.mpr (.inl ((row i).mpr (line.1 i _ b ?_)))
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨ne,mem⟩ := mem_erase.mp hk
      exact ord _ hi _ mem (lt_of_le_of_ne (lo k mem) (pos.injective.ne ne.symm))
    exact (col k).mp hk i
  have high : ((U.erase j) ∪ R).card ≤ A := by
    by_contra! b
    apply disjoint_left.mp dis hj
    refine mem_union.mpr (.inr ((col j).mpr (line.2 j _ b ?_)))
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨ne,mem⟩ := mem_erase.mp hk
      exact ord _ mem _ hj (lt_of_le_of_ne (up k mem) (pos.injective.ne ne))
    exact (row k).mp hk j
  rw [card_union_of_disjoint (dis.mono (erase_subset _ _) subset_union_right),card_erase_of_mem hi] at low
  rw [card_union_of_disjoint (dis.mono (erase_subset _ _) subset_union_left),card_erase_of_mem hj] at high
  omega

theorem two_chains {G : Fin n → Fin n → Prop} (line : Lines G A B)
    (S : Sides n) (size : A+B+3 ≤ S.size)
    (ord : ∀ i j, S.before i j → G i j) : ∀ i j, G i j := by
  classical
  by_contra! bad
  obtain ⟨i,j,bad⟩ := bad
  let R := univ.filter fun k => ∀ l, G k l
  let C := univ.filter fun l => ∀ k, G k l
  have row (k) : k ∈ R ↔ ∀ l, G k l := by simp [R]
  have col (l) : l ∈ C ↔ ∀ k, G k l := by simp [C]
  have ra : R.card ≤ A := le_of_not_gt fun e =>
    bad (line.2 j R e (fun k hk => (row k).mp hk j) i)
  have cb : C.card ≤ B := le_of_not_gt fun e =>
    bad (line.1 i C e (fun k hk => (col k).mp hk i) j)
  let T := R ∪ C
  have left := chain_bound line R C row col ra cb S.pos (S.l \ T) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (fun k hk l hl h => ord k l ⟨.inl ⟨(mem_sdiff.mp hk).1,(mem_sdiff.mp hl).1⟩,h⟩)
  have right := chain_bound line R C row col ra cb S.pos (S.r \ T) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (fun k hk l hl h => ord k l ⟨.inr ⟨(mem_sdiff.mp hk).1,(mem_sdiff.mp hl).1⟩,h⟩)
  have count := card_le_card (show S.l ∪ S.r ⊆ ((S.l \ T) ∪ (S.r \ T)) ∪ T by
    intro k h
    by_cases t : k ∈ T
    · exact mem_union_right _ t
    simpa [t] using h)
  rw [card_union_of_disjoint S.dis] at count
  have e := card_union_le ((S.l \ T) ∪ (S.r \ T)) T
  have f := card_union_le (S.l \ T) (S.r \ T)
  have g : T.card ≤ R.card + C.card := card_union_le _ _
  unfold Sides.size at size
  omega

#print axioms two_chains
end Harborth.EvenStage.BundleAll
