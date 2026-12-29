import Published567CorridorJoinBound

/-! The minimum over all ordinary drawings agrees with the good-arc
minimum at every size, whether or not the Harborth value is known. -/
namespace Harborth.TripArc
open Harborth.Upper
variable {l m n : ℕ} (G : Drawing l m n)

private theorem Drawing.separate_of_hit {e d : Edge l m n} (ne : e ≠ d)
    {z : Point} (nv : z ∉ Set.range G.pos)
    (he : z ∈ Set.range (G.arc e)) (hd : z ∈ Set.range (G.arc d)) : Separate e d := by
  by_contra inc
  rcases G.incident e d ne inc z he hd with h|h <;> exact nv ⟨_,h.symm⟩

def Drawing.asOrdinary : Ordinary l m n where
  pos := G.pos
  inj := G.inj
  arc := G.arc
  cont := G.cont
  simple := G.simple
  start := G.start
  finish := G.finish
  noVertex := G.noVertex
  finite := by
    intro e d ne
    by_cases sep : Separate e d
    · exact (G.once e d sep).finite
    refine (Set.finite_range G.pos).subset ?_
    intro z h
    rcases G.incident e d ne sep z h.1 h.2 with hz|hz <;> exact ⟨_,hz.symm⟩
  noTriple := by
    intro e d g ed dg eg z nv he hd hg
    exact G.noTriple e d g (G.separate_of_hit ed nv he hd) (G.separate_of_hit dg nv hd hg)
      (G.separate_of_hit eg nv he hg) z he hd hg

theorem Drawing.ordinary_reduced : G.asOrdinary.Reduced := by
  constructor
  · intro e d ne inc
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      inc (G.separate_of_hit ne hz.2 hz.1.1 hz.1.2)
  · intro e d sep z hz w hw
    exact G.once e d sep hz.1 hw.1

theorem Drawing.ordinary_cost : G.asOrdinary.cost = count G :=
  (G.asOrdinary.count_toDrawing G.ordinary_reduced).symm

theorem Ordinary.minimum_all (l m n : ℕ) : IsLeast (Set.range (@Ordinary.cost l m n)) (cr l m n) := by
  obtain ⟨G,eq⟩ : ∃ G : Drawing l m n, count G = cr l m n :=
    Nat.sInf_mem (s := Set.range (@count l m n)) ⟨_,TripArc.witness l m n⟩
  refine ⟨⟨G.asOrdinary,G.ordinary_cost.trans eq⟩,?_⟩
  rintro _ ⟨D,rfl⟩
  exact D.cr_le_all

theorem Ordinary.minimum_small (small : min l (min m n) ≤ 7) :
    IsLeast (Set.range (@Ordinary.cost l m n)) (Harborth.MainConjecture.H l m n) := by
  rw [← (Headline.minima small).1]
  exact Ordinary.minimum_all l m n

#print axioms Drawing.ordinary_cost
#print axioms Ordinary.minimum_all
#print axioms Ordinary.minimum_small
end Harborth.TripArc
