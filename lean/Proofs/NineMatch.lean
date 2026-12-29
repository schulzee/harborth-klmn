import NineMatchSource

/-! Common exceptional target in the nine-node quadratic case.
Two unchanged edges remain available after a split through a fresh
vertex. The exception on either unchanged edge determines the target. -/
namespace Harborth.EvenStage.Nine
open Finset Matching
variable {ι : Type} {M : ι → Mask} {O : Finset Ix}

def Shared (M : ι → Mask) (O : Finset Ix) :=
  ∀ {a b c d e f}, Triple M O a b c d e f → ∃ t, ¬ Edge M (insert t O) a b ∧
    ¬ Edge M (insert t O) c d ∧ ¬ Edge M (insert t O) e f

namespace Matching

lemma replace_edge (ho : O.card ≤ 1) (cmp : Shared M O)
    {a b c d x y t : Ix} (f : Edge M O a b) (g : Edge M O c d)
    (h : Apart a b c d) (s : ¬ Edge M (insert t O) a b)
    (p : Apart x y a b) (q : Apart x y c d) : ¬ Edge M (insert t O) x y := by
  intro r
  obtain ⟨j,z,w,_⟩ := cmp (show Triple M O x y a b c d from ⟨Matching.mono r,f,g,p,q,h⟩)
  rw [Matching.unique ho f s w] at r
  exact z r

lemma target (ho : O.card ≤ 1) (cmp : Shared M O) (trip : Three M O) :
    ∃ t, t ∉ O ∧ ∀ k, Gauge (M k) ∅ (insert t O) := by
  obtain ⟨a,b,c,d,e,f,m⟩ := trip
  obtain ⟨t,s,u,_⟩ := cmp m
  have outside : t ∉ O := by
    intro ht
    rw [insert_eq_of_mem ht] at s
    exact s m.one
  let T : Finset Ix := {a,b,c,d,e,f}
  have size : T.card ≤ 6 := by
    have := card_insert_le a ({b,c,d,e,f} : Finset Ix)
    have := card_insert_le b ({c,d,e,f} : Finset Ix)
    have := four c d e f
    unfold T
    omega
  have kill (x y : Ix) (hy : y ∉ T) : ¬ Edge M (insert t O) x y := by
    simp only [T,mem_insert,mem_singleton,not_or] at hy
    rcases hy with ⟨ya,yb,yc,yd,ye,yf⟩
    by_cases ab : x ≠ a ∧ x ≠ b
    · by_cases cd : x ≠ c ∧ x ≠ d
      · exact replace_edge ho cmp m.one m.two m.h12 s
          ⟨ab.1,ab.2,ya,yb⟩ ⟨cd.1,cd.2,yc,yd⟩
      have ef : x ≠ e ∧ x ≠ f := by
        rcases m.h23 with ⟨ce,cf,de,df⟩
        by_cases xc : x = c
        · subst x; exact ⟨ce,cf⟩
        obtain rfl : x = d := of_not_not fun xd => cd ⟨xc,xd⟩
        exact ⟨de,df⟩
      exact replace_edge ho cmp m.one m.three m.h13 s
        ⟨ab.1,ab.2,ya,yb⟩ ⟨ef.1,ef.2,ye,yf⟩
    have other {i j} (ap : Apart a b i j) (yi : y ≠ i) (yj : y ≠ j) : Apart x y i j := by
      by_cases xa : x = a
      · subst x; exact ⟨ap.1,ap.2.1,yi,yj⟩
      obtain rfl : x = b := of_not_not fun xb => ab ⟨xa,xb⟩
      exact ⟨ap.2.2.1,ap.2.2.2,yi,yj⟩
    exact replace_edge ho cmp m.two m.three m.h23 u
      (other m.h12 yc yd) (other m.h13 ye yf)
  refine ⟨t,outside,gauge (by have := card_insert_le t O; omega) (by simp) ?_⟩
  intro x y _ _ edge
  obtain ⟨z,hz,h|h⟩ := split_edge edge T size
  · exact kill _ _ hz h
  · exact kill _ _ hz h

end Matching

theorem quadratic (ho : O.card ≤ 1) (cmp : Shared M O) :
    (∃ S : Finset Ix, S.card ≤ 2 ∧ ∀ k, Gauge (M k) S O) ∨
    (∃ t, t ∉ O ∧ ∀ k, Gauge (M k) ∅ (insert t O)) := by
  by_cases h : Three M O
  · exact .inr (Matching.target ho cmp h)
  · exact .inl (Matching.source ho h)

#print axioms quadratic
end Harborth.EvenStage.Nine
