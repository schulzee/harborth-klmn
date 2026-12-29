import NineMatch

/-! §8, collision Lemma, Steps 5–6. Each pair of colliding edges has
a common deviation set. Two distinct exceptional labels on that set
must collide on the third pair. That cannot happen for a second
comparison, since the deviation set of the first edge is unique. -/
namespace Harborth.EvenStage.Nine
open Finset
variable {ι : Type} {M : ι → Mask} {O D E : Finset Ix} {a b c d e f : Ix}

def Deviations (M : ι → Mask) (O : Finset Ix) (a b : Ix) (D : Finset Ix) :=
  ∃ γ : ι → Bool, ∀ j, j ∈ D ↔ j ∉ O ∧ a ≠ j ∧ b ≠ j ∧
    (fun k => M k a j ^^ M k b j) ≠ γ

def Comparison (M : ι → Mask) (O : Finset Ix) (a b c d e f : Ix) :=
  ∃ D, Deviations M O a b D ∧ Deviations M O c d D ∧
    (D.card ≤ 1 ∨ D ⊆ {e,f})

namespace Deviations

lemma unique (ho : O.card ≤ 1) (hD : D.card ≤ 2) (hE : E.card ≤ 2)
    (p : Deviations M O a b D) (q : Deviations M O a b E) : D = E := by
  obtain ⟨γ,h⟩ := p
  obtain ⟨γ',h'⟩ := q
  obtain ⟨j,hj⟩ := Matching.fresh (T:=insert a (insert b (O ∪ (D ∪ E)))) (by
    have := card_union_le D E
    have := card_union_le O (D ∪ E)
    have := card_insert_le b (O ∪ (D ∪ E))
    have := card_insert_le a (insert b (O ∪ (D ∪ E)))
    omega)
  simp only [mem_insert,mem_union,not_or] at hj
  obtain ⟨ja,jb,jo,jd,je⟩ := hj
  have g : (fun k => M k a j ^^ M k b j) = γ :=
    of_not_not fun ne => jd ((h j).mpr ⟨jo,Ne.symm ja,Ne.symm jb,ne⟩)
  have g' : (fun k => M k a j ^^ M k b j) = γ' :=
    of_not_not fun ne => je ((h' j).mpr ⟨jo,Ne.symm ja,Ne.symm jb,ne⟩)
  have : γ = γ' := g.symm.trans g'
  rw [← this] at h'
  ext i
  exact (h i).trans (h' i).symm

lemma excludes (p : Deviations M O a b D) {j : Ix} (hj : j ∈ D) : a ≠ j ∧ b ≠ j := by
  obtain ⟨_,h⟩ := p
  exact ⟨((h j).mp hj).2.1,((h j).mp hj).2.2.1⟩

lemma constant (p : Deviations M O a b D) {t : Ix} (ht : D ⊆ {t}) :
    ¬ Edge M (insert t O) a b := by
  obtain ⟨γ,h⟩ := p
  rintro ⟨_,k,j,l,hj,hl,aj,bj,al,bl,ne⟩
  have eq (i) (hi : i ∉ insert t O) (ai : a ≠ i) (bi : b ≠ i) :
      (fun k => M k a i ^^ M k b i) = γ := by
    simp only [mem_insert,not_or] at hi
    exact of_not_not fun x => hi.1 (mem_singleton.mp (ht ((h i).mpr ⟨hi.2,ai,bi,x⟩)))
  exact ne (congrFun ((eq j hj aj bj).trans (eq l hl al bl).symm) k)

end Deviations

lemma compare_small (h : D.card ≤ 1 ∨ D ⊆ {e,f}) : D.card ≤ 2 := by
  rcases h with h|h
  · omega
  have := card_insert_le e ({f} : Finset Ix)
  rw [card_singleton] at this
  exact (card_le_card h).trans this

theorem common (ho : O.card ≤ 1)
    (p : Comparison M O a b c d e f) (q : Comparison M O a b e f c d) :
    ∃ t, ¬ Edge M (insert t O) a b ∧ ¬ Edge M (insert t O) c d ∧
      ¬ Edge M (insert t O) e f := by
  obtain ⟨D,x,y,size⟩ := p
  obtain ⟨E,x',z,size'⟩ := q
  obtain rfl := Deviations.unique ho (compare_small size) (compare_small size') x x'
  have small : D.card ≤ 1 := by
    rcases size with s|s
    · exact s
    have empty : D = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have ne := z.excludes hi
      have sub := s hi
      simp only [mem_insert,mem_singleton] at sub
      exact sub.elim (fun h => ne.1 h.symm) (fun h => ne.2 h.symm)
    simp [empty]
  obtain ⟨t,sub⟩ : ∃ t : Ix, D ⊆ {t} := by
    by_cases empty : D = ∅
    · exact ⟨0,by simp [empty]⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
    exact ⟨j,fun i hi => mem_singleton.mpr (card_le_one.mp small i hi j hj)⟩
  exact ⟨t,x.constant sub,y.constant sub,z.constant sub⟩

theorem from_comparisons (ho : O.card ≤ 1)
    (cmp : ∀ {a b c d e f}, Triple M O a b c d e f → Comparison M O a b c d e f) :
    (∃ S : Finset Ix, S.card ≤ 2 ∧ ∀ k, Gauge (M k) S O) ∨
    (∃ t, t ∉ O ∧ ∀ k, Gauge (M k) ∅ (insert t O)) := by
  apply quadratic ho
  intro a b c d e f m
  rcases m.h23 with ⟨ce,cf,de,df⟩
  exact common ho (cmp m) (cmp ⟨m.one,m.three,m.two,m.h13,m.h12,
    ⟨ce.symm,de.symm,cf.symm,df.symm⟩⟩)

#print axioms common
#print axioms from_comparisons
end Harborth.EvenStage.Nine
