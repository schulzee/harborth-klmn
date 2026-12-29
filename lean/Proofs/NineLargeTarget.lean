import NineQuot

/-! Nine-node quadratic case, the large target pair. Glue representations
on intersecting blocks. This treats the source and target cases uniformly. -/
namespace Harborth.EvenStage.Nine
open Finset
variable {M N : Mask} {U V S O P : Finset Ix}

namespace Large

lemma weaken (h : Gauge M U O) (hu : U ⊆ V) (ho : O ⊆ P) : Gauge M V P := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun i j ne hi hj => e i j ne (mt (@hu i) hi) (mt (@ho j) hj)⟩

lemma add (h : Gauge M U O) (g : Gauge N V P) : Gauge (diff M N) (U ∪ V) (O ∪ P) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  refine ⟨fun i => a i ^^ c i,fun j => b j ^^ d j,?_⟩
  intro i j ne hi hj
  simp only [mem_union,not_or] at hi hj
  rw [diff,e i j ne hi.1 hj.1,f i j ne hi.2 hj.2]
  simp only [Bool.xor_comm,Bool.xor_left_comm]

lemma glue (h : Gauge M U O) (g : Gauge M V O) (hu : (U ∪ V).card ≤ 4)
    (ho : O.card ≤ 4) : Gauge M (U ∩ V) O := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  obtain ⟨l,hl⟩ := Matching.fresh (T:=O) (by omega)
  have eq (j) (hj : j ∉ O) : (b j ^^ d j) = (b l ^^ d l) := by
    obtain ⟨i,hi,ji,li,_⟩ := Matching.fresh3 hu j l l
    simp only [mem_union,not_or] at hi
    have r := (e i j ji.symm hi.1 hj).symm.trans (f i j ji.symm hi.2 hj)
    have s := (e i l li.symm hi.1 hl).symm.trans (f i l li.symm hi.2 hl)
    revert r s
    cases a i <;> cases c i <;> cases b j <;> cases d j <;> cases b l <;> cases d l <;> decide
  refine ⟨fun i => if i ∈ U then c i ^^ (b l ^^ d l) else a i,b,?_⟩
  intro i j ne hi hj
  dsimp only
  split
  next t =>
    rw [f i j ne (fun v => hi (mem_inter.mpr ⟨t,v⟩)) hj,← eq j hj]
    cases c i <;> cases b j <;> cases d j <;> decide
  next t => exact e i j ne t hj

lemma swap (h : Gauge M U O) : Gauge (Function.swap M) O U := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,fun i j ne hi hj => (e j i ne.symm hj hi).trans (Bool.xor_comm _ _)⟩
def Small (M : Mask) : Prop :=
  (∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge M U ∅) ∨ ∃ j, Gauge M ∅ {j}

lemma setup {j : Ix} (small : Small M) (big : ¬ Gauge M ∅ {j}) :
    ∃ U O : Finset Ix, U.card + 2*O.card ≤ 2 ∧ j ∉ O ∧ Gauge M U O := by
  rcases small with ⟨U,h,e⟩|⟨l,e⟩
  · exact ⟨U,∅,by simpa,by simp,e⟩
  · exact ⟨∅,{l},by simp,by simpa using (show j ≠ l by rintro rfl; exact big e),e⟩

lemma two (M N : Mask) {j : Ix} (a : Small M) (b : Small N)
    (t : Gauge (diff M N) ∅ {j})
    (bad : ¬ ∃ I : Finset Ix, I.card ≤ 2 ∧ Gauge (diff M N) I ∅) :
    ∃ i, Gauge M {i} {j} := by
  have back (I) (h : Gauge N I ∅) : Gauge M I {j} := by
    have e := add t h
    simpa [show diff (diff M N) N = M by funext i l; simp [diff]] using e
  by_cases x : Gauge M ∅ {j}
  · exact ⟨0,weaken x (empty_subset _) (Subset.refl _)⟩
  by_cases y : Gauge N ∅ {j}
  · have e := add t y
    have z : Gauge M ∅ {j} := by
      simpa [show diff (diff M N) N = M by funext i l; simp [diff]] using e
    exact (x z).elim
  obtain ⟨U,O,ho,jo,g⟩ := setup a x
  obtain ⟨V,P,hp,jp,h⟩ := setup b y
  have hu := card_union_le U V
  have hv := card_union_le O P
  have large : 2 < (U ∪ V).card := by
    by_contra! sm
    apply bad
    refine ⟨U ∪ V,sm,?_⟩
    have both := glue (swap (weaken t (empty_subset (U ∪ V)) (Subset.refl _))) (swap (add g h))
      (by have := card_union_le ({j} : Finset Ix) (O ∪ P); rw [card_singleton] at this; omega) (by omega)
    rw [show ({j} : Finset Ix) ∩ (O ∪ P) = ∅ by ext; simp; grind] at both
    exact swap both
  have uo : O = ∅ := card_eq_zero.mp (by omega)
  have vp : P = ∅ := card_eq_zero.mp (by omega)
  subst O P
  have inter : (U ∩ V).card ≤ 1 := by have := card_union_add_card_inter U V; omega
  have z := glue (weaken g (Subset.refl _) (empty_subset _)) (back V h) (by omega) (by simp)
  by_cases q : (U ∩ V).Nonempty
  · obtain ⟨i,hi⟩ := q
    exact ⟨i,weaken z (fun l hl => mem_singleton.mpr (card_le_one.mp inter l hl i hi)) (Subset.refl _)⟩
  · rw [not_nonempty_iff_eq_empty.mp q] at z
    contradiction
end Large

/-- Every binary column representative in the large-target case has at
least three labels of either bit, away from its own diagonal position. -/
lemma large_classes (M : Mask) (j : Ix) (a b χ : Ix → Bool)
    (e : ∀ i t, i ≠ t → M i t = (a i ^^ b t ^^ (if t = j then χ i else false)))
    (bad : ¬ ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge M U ∅) (v : Bool) :
    3 ≤ (univ.filter fun i => i ≠ j ∧ χ i = v).card := by
  by_contra! small
  apply bad
  refine ⟨_,Nat.le_of_lt_succ small,a,fun t => b t ^^ (if t = j then !v else false),?_⟩
  intro i t ne out _
  rw [e i t ne]
  by_cases tj : t = j
  · subst t
    have hv : χ i ≠ v := fun h => out (mem_filter.mpr ⟨mem_univ _,ne,h⟩)
    have eq : χ i = !v := by cases z : χ i <;> cases v <;> simp_all
    simp [eq]
  · simp [tj]

theorem large_target {M : Fin 10 → Mask} {S : Finset (Fin 10)}
    (pair : ∀ a ∈ S, ∀ b ∈ S, (∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge (diff (M a) (M b)) U ∅) ∨
      (∃ j, Gauge (diff (M a) (M b)) ∅ {j})) {a b : Fin 10} (ha : a ∈ S) (hb : b ∈ S)
    (bad : ¬ ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge (diff (M a) (M b)) U ∅) :
    ∃ j, ∀ c ∈ S, ∃ i, Gauge (diff (M c) (M a)) {i} {j} := by
  obtain ⟨j,hj⟩ := (pair a ha b hb).resolve_left bad
  refine ⟨j,fun c hc => ?_⟩
  have e : diff (diff (M c) (M a)) (diff (M c) (M b)) = diff (M a) (M b) := by
    funext i l
    simp only [diff]
    cases M c i l <;> cases M a i l <;> cases M b i l <;> decide
  apply Large.two _ _ (pair c hc a ha) (pair c hc b hb)
  · rw [e]; exact hj
  · rw [e]; exact bad

#print axioms large_classes
#print axioms large_target
end Harborth.EvenStage.Nine
