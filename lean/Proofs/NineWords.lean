import NineWordDefs
import NineQuot
import ParallelSmallOddDetector

/-! K567 §8. In each row normalize one off-diagonal entry to zero.
Two sparse representatives cannot differ by a nonconstant target term:
any two targets have a common source outside the three exceptional sets. -/
namespace Harborth.EvenStage.Nine
open Finset
noncomputable section
namespace Words

private def pivot (i : Ix) := (exists_ne i).choose
private lemma pivot_ne (i : Ix) : i ≠ pivot i := (exists_ne i).choose_spec.symm

private structure Rep (A : Mask) (W : Word) : Prop where
  diag : ∀ i, W i i = false
  pin : ∀ i, W i (pivot i) = false
  small : ∃ U : Finset Ix, U.card ≤ 2 ∧ ∀ i ∉ U, ∀ j, W i j = false
  equiv : Gauge (diff A W) ∅ ∅

private lemma represent {A : Mask} {U : Finset Ix} (hu : U.card ≤ 2) (g : Gauge A U ∅) :
    ∃ W, Rep A W := by
  obtain ⟨a,b,g⟩ := g
  let c i := A i (pivot i) ^^ b (pivot i)
  let W : Word := fun i j => if i=j then false else A i j ^^ (c i ^^ b j)
  refine ⟨W,fun i => by simp [W],fun i => ?_,⟨U,hu,?_⟩,c,b,?_⟩
  · simp [W,c,pivot_ne]
  · intro i hi j
    by_cases eq : i=j
    · simp [W,eq]
    simp [W,eq,c,g i j eq hi (notMem_empty _),g i _ (pivot_ne i) hi (notMem_empty _)]
  · intro i j ij _ _
    simp [diff,W,ij]

private lemma mix {A B : Mask} {U V : Finset Ix}
    (g : Gauge A U ∅) (h : Gauge B V ∅) : Gauge (diff A B) (U ∪ V) ∅ := by
  obtain ⟨a,b,t⟩ := g
  obtain ⟨c,d,w⟩ := h
  refine ⟨fun i => a i ^^ c i,fun j => b j ^^ d j,?_⟩
  intro i j ij hi hj
  simp only [mem_union,not_or] at hi
  rw [diff,t _ _ ij hi.1 hj,w _ _ ij hi.2 hj]
  exact (show ∀ p q r s : Bool, ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) by decide)
    _ _ _ _

private lemma compare {A B Z : Mask} {X Y : Word} {U : Finset Ix}
    (x : Rep (diff A Z) X) (y : Rep (diff B Z) Y) (hu : U.card ≤ 2)
    (g : Gauge (diff A B) U ∅) : differ X Y ⊆ U := by
  have e := mix (mix x.equiv y.equiv) g
  have swap : diff (diff (diff (diff A Z) X) (diff (diff B Z) Y)) (diff A B) = diff X Y := by
    funext i j
    exact (show ∀ a b z x y : Bool,
      ((((a ^^ z) ^^ x) ^^ ((b ^^ z) ^^ y)) ^^ (a ^^ b)) = (x ^^ y) by decide) _ _ _ _ _
  rw [swap,empty_union,empty_union] at e
  obtain ⟨a,b,r⟩ := e
  obtain ⟨V,hv,v⟩ := x.small
  obtain ⟨T,ht,t⟩ := y.small
  have same (j k : Ix) : b j = b k := by
    obtain ⟨l,hl⟩ := Matching.fresh (T:=insert j (insert k (U ∪ V ∪ T))) (by
      have := card_union_le U V
      have := card_union_le (U ∪ V) T
      have := card_insert_le k (U ∪ V ∪ T)
      have := card_insert_le j (insert k (U ∪ V ∪ T))
      omega)
    simp only [mem_insert,mem_union,not_or] at hl
    obtain ⟨lj,lk,⟨lu,lv⟩,lt⟩ := hl
    have eq (i) (li : l ≠ i) := r l i li lu (notMem_empty _)
    have s := eq j lj
    have q := eq k lk
    simp only [diff,v _ lv,t _ lt] at s q
    exact (show ∀ p q r : Bool, (false ^^ false) = (p ^^ q) →
      (false ^^ false) = (p ^^ r) → q=r by decide) _ _ _ s q
  intro i hi
  by_contra out
  apply mem_differ.mp hi
  funext j
  by_cases ij : i=j
  · subst j; rw [x.diag,y.diag]
  have s := r i j ij out (notMem_empty _)
  rw [same j (pivot i),← r _ _ (pivot_ne i) out (notMem_empty _),diff,diff,x.pin,y.pin] at s
  exact (show ∀ a b : Bool, (a ^^ b) = (false ^^ false) → a=b by decide) _ _ s

private lemma align {A Z : Mask} {X : Word} (x : Rep (diff A Z) X) (B : Word) :
    Gauge (diff A (diff Z B)) (differ X B) ∅ := by
  obtain ⟨a,b,h⟩ := x.equiv
  refine ⟨a,b,?_⟩
  intro i j ij hi hj
  have eq : X i = B i := by simpa using hi
  rw [← h i j ij (notMem_empty _) hj]
  simp only [diff,eq,Bool.xor_assoc]

end Words

open Words
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

theorem wordsOn {ι : Type} (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u) (M : ι → Mask)
    (S : Finset ι) (size : 6 ≤ S.card)
    (g : ∀ a ∈ S, ∀ b ∈ S, ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge (diff (M a) (M b)) U ∅) :
    ∃ (W : ι → Word) (Z : Mask),
      (∀ a ∈ S, ∀ b ∈ S, (differ (W a) (W b)).card ≤ 2) ∧
      (∀ a ∈ S, ∀ B : Word, Gauge (diff (M a) (diff Z B)) (differ (W a) B) ∅) ∧
      (∀ a ∈ S, ∀ b ∈ S, Gauge (diff (M a) (M b)) ∅ ∅ → W a = W b) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        3 ≤ (differ (W a) (W b) ∪ differ (W a) (W c)).card → ∀ v : Fin 3 → K,
        Kernel u (diff (M a) (M b)) ∅ 0 v → Kernel u (diff (M a) (M c)) ∅ 0 v → v = 0 := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have reps (a) (ha : a ∈ S) : ∃ X : Word, Rep (diff (M a) (M z)) X := by
    obtain ⟨U,hu,e⟩ := g a ha z hz
    exact represent hu e
  choose! W hW using reps
  refine ⟨W,M z,?_,fun a ha B => align (hW a ha) B,?_,?_⟩
  · intro a ha b hb
    obtain ⟨U,hu,e⟩ := g a ha b hb
    exact (card_le_card (Words.compare (hW a ha) (hW b hb) hu e)).trans hu
  · intro a ha b hb gauge
    funext i
    by_contra ne
    exact notMem_empty i (Words.compare (hW a ha) (hW b hb) (by simp) gauge (mem_differ.mpr ne))
  intro a ha b hb c hc count v ab ac
  have roots (t) (ht : t ∈ S) (ker : Kernel u (diff (M a) (M t)) ∅ 0 v)
      (i : Ix) (hi : i ∈ differ (W a) (W t)) : ∑ k, v k * u i ^ k.val = 0 := by
    obtain ⟨U,hu,e⟩ := g a ha t ht
    have h := kernel_root u ind _ ∅ (by simp) 0 v (by decide) ker U hu e
    have low := (card_filter_le U (fun i => (∑ k, v k * u i ^ k.val) = 0)).trans hu
    exact (mem_filter.mp (Words.compare (hW a ha) (hW t ht) low h hi)).2
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp count
  let p : Fin 3 → Ix := ![i,j,k]
  have inj : Function.Injective p := by
    intro r t
    fin_cases r <;> fin_cases t <;> simp [p,ij,ik,jk,ij.symm,ik.symm,jk.symm]
  apply Harborth.ParallelSmallOdd.uni_inj (ind.injective.comp inj)
  intro m
  have hm : p m ∈ differ (W a) (W b) ∪ differ (W a) (W c) := by
    fin_cases m
    · exact hi
    · exact hj
    · exact hk
  exact (mem_union.mp hm).elim (roots b hb ab _) (roots c hc ac _)

theorem words (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u) (M : Fin 10 → Mask)
    (S : Finset (Fin 10)) (size : 6 ≤ S.card)
    (g : ∀ a ∈ S, ∀ b ∈ S, ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge (diff (M a) (M b)) U ∅) :
    ∃ (W : Fin 10 → Word) (Z : Mask),
      (∀ a ∈ S, ∀ b ∈ S, (differ (W a) (W b)).card ≤ 2) ∧
      (∀ a ∈ S, ∀ B : Word, Gauge (diff (M a) (diff Z B)) (differ (W a) B) ∅) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        3 ≤ (differ (W a) (W b) ∪ differ (W a) (W c)).card → ∀ v : Fin 3 → K,
        Kernel u (diff (M a) (M b)) ∅ 0 v → Kernel u (diff (M a) (M c)) ∅ 0 v → v = 0 := by
  obtain ⟨W,Z,d,r,_,t⟩ := wordsOn u ind M S size g
  exact ⟨W,Z,d,r,t⟩

#print axioms words
end
end Harborth.EvenStage.Nine
