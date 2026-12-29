import Published567Polygonize

/-! §2. The minimum is taken among all polygonal ordinary drawings.
Strict exchanges need not preserve the positions or crossing labels. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n)

private lemma endpoints_of_mem {v : V l m n} {e : Edge l m n}
    (h : D.pos v ∈ Set.range (D.arc e)) :
    v = (ends e).1 ∨ v = (ends e).2 := by
  by_contra! bad
  exact D.noVertex e v bad.1 bad.2 h

private lemma distinct {e d : Edge l m n} (s : Separate e d) : e ≠ d := by
  rintro rfl
  exact s.1 rfl

lemma separate_meeting {e d : Edge l m n} (s : Separate e d) {z : Point}
    (he : z ∈ Set.range (D.arc e)) (hd : z ∈ Set.range (D.arc d)) :
    z ∈ D.meetings e d := by
  refine ⟨⟨he,hd⟩,?_⟩
  rintro ⟨v,rfl⟩
  have a := D.endpoints_of_mem he
  have b := D.endpoints_of_mem hd
  unfold Separate at s
  grind

structure Reduced : Prop where
  clean : ∀ e d, e ≠ d → ¬Separate e d → D.meetings e d = ∅
  once : ∀ e d, Separate e d → (D.meetings e d).Subsingleton

def toDrawing (r : D.Reduced) : Drawing l m n where
  pos := D.pos
  inj := D.inj
  arc := D.arc
  cont := D.cont
  simple := D.simple
  start := D.start
  finish := D.finish
  noVertex := D.noVertex
  incident := by
    intro e d ne h z he hd
    have hz : z ∈ Set.range D.pos := by
      by_contra off
      have m : z ∈ D.meetings e d := ⟨⟨he,hd⟩,off⟩
      rw [r.clean e d ne h] at m
      exact m
    obtain ⟨v,rfl⟩ := hz
    exact (D.endpoints_of_mem he).imp (congrArg D.pos) (congrArg D.pos)
  once := by
    intro e d s z hz w hw
    exact r.once e d s (D.separate_meeting s hz.1 hz.2) (D.separate_meeting s hw.1 hw.2)
  noTriple := by
    intro e d g ed dg eg z he hd
    exact D.noTriple e d g (distinct ed) (distinct dg) (distinct eg) z
      (D.separate_meeting ed he hd).2 he hd

theorem count_toDrawing (r : D.Reduced) : TripArc.count (D.toDrawing r) = D.cost := by
  unfold TripArc.count cost
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  by_cases s : Separate e d
  · rw [if_neg (distinct s)]
    by_cases h : hits (D.toDrawing r) e d
    · obtain ⟨z,he,hd⟩ := Set.not_disjoint_iff.mp h.2
      have hz := D.separate_meeting s he hd
      have eq : D.meetings e d = {z} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hz,fun _ hw => r.once e d s hw hz⟩
      rw [if_pos h,eq,Set.ncard_singleton]
    · have eq : D.meetings e d = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact h ⟨s,Set.not_disjoint_iff.mpr ⟨z,hz.1⟩⟩
      rw [if_neg h,eq,Set.ncard_empty]
  · rw [if_neg (show ¬hits (D.toDrawing r) e d from fun h => s h.1)]
    split
    · rfl
    · rename_i ne; rw [r.clean e d ne s,Set.ncard_empty]

theorem least_polygonal (poly : D.Polygonal) :
    ∃ E : Ordinary l m n, E.Polygonal ∧ E.cost ≤ D.cost ∧
      ∀ R : Ordinary l m n, R.Polygonal → E.cost ≤ R.cost := by
  let S := {k : ℕ | ∃ E : Ordinary l m n, E.Polygonal ∧ E.cost = k}
  have mem : D.cost ∈ S := ⟨D,poly,rfl⟩
  obtain ⟨E,h,c⟩ := Nat.sInf_mem (s:=S) ⟨_,mem⟩
  exact ⟨E,h,c.le.trans (Nat.sInf_le mem),fun R hr =>
    c.le.trans (Nat.sInf_le (s:=S) ⟨R,hr,rfl⟩)⟩

def Cheaper := ∃ R : Ordinary l m n, R.Polygonal ∧ R.cost < D.cost

theorem minimum
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z))
    (incident : ∀ E : Ordinary l m n, E.Polygonal → ∀ e d, e ≠ d → ¬ Separate e d →
      ∀ z ∈ E.meetings e d, E.Cheaper)
    (repeatHit : ∀ E : Ordinary l m n, E.Polygonal → ∀ e d, Separate e d →
      ∀ z ∈ E.meetings e d, ∀ w ∈ E.meetings e d, z ≠ w → E.Cheaper) :
    ∃ G : Drawing l m n, TripArc.count G ≤ D.cost := by
  obtain ⟨P,_,poly,_,eq,_⟩ := D.polygonize axis
  obtain ⟨E,h,le,least⟩ := P.least_polygonal poly
  have no : ¬ E.Cheaper := by
    rintro ⟨R,hr,lt⟩
    exact lt.not_ge (least R hr)
  have reduced : E.Reduced :=
    ⟨fun e d ne s => Set.eq_empty_iff_forall_notMem.mpr fun z hz => no (incident E h e d ne s z hz),
      fun e d s z hz w hw => by_contra fun ne => no (repeatHit E h e d s z hz w hw ne)⟩
  exact ⟨E.toDrawing reduced,(E.count_toDrawing reduced).le.trans (le.trans eq.le)⟩

#print axioms count_toDrawing
#print axioms minimum
end
end Harborth.TripArc.Ordinary
