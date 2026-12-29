import Published567Ordinary

/-! First paragraph of §2. Simultaneous radial replacement around all
vertices. Every edge keeps its endpoints, and every pair of distinct
edges keeps its entire intersection set and hence its counted cost. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Harborth.EvenStage.RealTierGeometry Dart
open scoped Classical
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n) {t : H l m n → unitInterval} {r : ℝ}

def updated (t : H l m n → unitInterval) (e : Edge l m n) :=
  revised D.half t (forward e) ∪ revised D.half t (flip (forward e))

variable (p : Ports D.half t r)
include p

lemma revised_edge (e : Edge l m n) : Collar.Arc (D.pos (ends e).1) (D.pos (ends e).2)
    (D.updated t e) := by
  let u := forward e
  have a := p.path D.arms u
  have b := (p.path D.arms (flip u)).symm
  have eq : D.half (flip u) 1 = D.half u 1 := by rw [endHalf,endHalf,edge_flip]
  rw [eq,D.beginHalf] at b
  rw [D.beginHalf] at a
  refine a.trans b ?_
  intro z hz h
  have ne : u ≠ flip u := fun e => Dart.ne u (congrArg src e)
  have k : z ∈ Set.range (D.half u) ∩ Set.range (D.half (flip u)) := by
    rw [← p.preserve ne]
    exact ⟨hz,h⟩
  exact D.common ne (edge_flip _).symm k.1 k.2

lemma pairwise {e d : Edge l m n} (ne : e ≠ d) :
    D.updated t e ∩ D.updated t d = Set.range (D.arc e) ∩ Set.range (D.arc d) := by
  have h {a b : H l m n} (eq : edge a = e) (eq' : edge b = d) : a ≠ b := by
    rintro rfl
    exact ne (eq.symm.trans eq')
  rw [D.cover e,D.cover d,updated,updated]
  simp only [Set.union_inter_distrib_right,Set.inter_union_distrib_left]
  rw [p.preserve (h (edge_forward _) (edge_forward _)),
    p.preserve (h (edge_forward _) ((edge_flip _).trans (edge_forward _))),
    p.preserve (h ((edge_flip _).trans (edge_forward _)) (edge_forward _)),
    p.preserve (h ((edge_flip _).trans (edge_forward _)) ((edge_flip _).trans (edge_forward _)))]

lemma avoid (e : Edge l m n) (v : V l m n) (a : v ≠ (ends e).1) (b : v ≠ (ends e).2) :
    D.pos v ∉ D.updated t e := by
  have arm : ∃ j : H l m n, src j = v := by
    by_cases h : color v = color (ends e).1
    · exact ⟨⟨(v,(ends e).2),by change color v ≠ _; rw [h]; exact edge_color e⟩,rfl⟩
    exact ⟨⟨(v,(ends e).1),h⟩,rfl⟩
  obtain ⟨j,hj⟩ := arm
  have mem : D.pos v ∈ revised D.half t j := by
    rw [← hj,← D.beginHalf]
    exact Or.inl (left_mem_segment ..)
  have step (i : H l m n) (ne : v ≠ src i) (hit : D.pos v ∈ revised D.half t i) : False := by
    have diff : i ≠ j := fun h => ne (hj.symm.trans (congrArg src h.symm))
    have z : D.pos v ∈ Set.range (D.half i) ∩ Set.range (D.half j) := by
      rw [← p.preserve diff]
      exact ⟨hit,mem⟩
    obtain ⟨u,eq⟩ := z.1
    exact ne (D.half_vertex _ _ _ eq).1
  exact fun h => Or.elim h (step (forward e) a) (step (flip (forward e)) b)

theorem realize :
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ (∀ e, Set.range (E.arc e) = D.updated t e) ∧
    (∀ e d, e ≠ d → E.meetings e d = D.meetings e d) ∧ E.cost = D.cost := by
  choose γ simple image using fun e => D.revised_edge p e
  have eq (e d) (ne : e ≠ d) : Set.range (γ e) ∩ Set.range (γ d) =
      Set.range (D.arc e) ∩ Set.range (D.arc d) := by
    rw [image,image,D.pairwise p ne]
  let E : Ordinary l m n := {
    pos := D.pos
    inj := D.inj
    arc := fun e => γ e
    cont := fun e => (γ e).continuous
    simple := simple
    start := fun e => (γ e).source
    finish := fun e => (γ e).target
    noVertex := by
      intro e v a b
      rw [image]; exact D.avoid p e v a b
    finite := by
      intro e d ne
      rw [eq e d ne]; exact D.finite e d ne
    noTriple := by
      intro e d g ed dg eg z hz x y w
      have h := eq e d ed ▸ (show z ∈ Set.range (γ e) ∩ Set.range (γ d) from ⟨x,y⟩)
      have k := eq d g dg ▸ (show z ∈ Set.range (γ d) ∩ Set.range (γ g) from ⟨y,w⟩)
      exact D.noTriple e d g ed dg eg z hz h.1 h.2 k.2 }
  have h (e d) (ne : e ≠ d) : E.meetings e d = D.meetings e d :=
    congrArg (fun A => A \ Set.range D.pos) (eq e d ne)
  refine ⟨E,rfl,image,h,?_⟩
  unfold cost
  congr 1
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by
    by_cases ne : e=d
    · simp [ne]
    rw [h e d ne]

omit p in
theorem vertex_disks (s : H l m n → unitInterval) (hs : ∀ i, 0 < s i) :
    ∃ r t, Ports D.half t r ∧ (∀ i, t i < s i) ∧
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ (∀ e, Set.range (E.arc e) = D.updated t e) ∧
    (∀ e d, e ≠ d → E.meetings e d = D.meetings e d) ∧ E.cost = D.cost := by
  obtain ⟨r,t,w,b⟩ := ports D.arms s hs
  exact ⟨r,t,w,b,D.realize w⟩

#print axioms vertex_disks
end
end Harborth.TripArc.Ordinary
