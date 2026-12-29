import Published567Vertices

/-! The vertex replacement agrees with the old drawing on an entire
neighborhood of each meeting away from the vertices. Any local condition
on the edge images, in particular transversality, therefore persists. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Filter Topology
noncomputable section
variable {I : Type} [Fintype I] {f : I → unitInterval → Point} {t : I → unitInterval} {r : ℝ}

lemma Ports.near (p : Ports f t r) (A : Arms f) {z : Point}
    (notStart : ∀ i, z ≠ f i 0)
    (other : ∀ i, ∃ j, i ≠ j ∧ z ∈ Set.range (f j)) :
    ∀ᶠ w in 𝓝 z, ∀ i, w ∈ revised f t i ↔ w ∈ Set.range (f i) := by
  apply eventually_all.mpr
  intro i
  obtain ⟨j,ne,hj⟩ := other i
  have early : z ∉ f i '' Set.Iic (t i) := by
    rintro ⟨u,hu,rfl⟩
    have lt : 0 < u := lt_of_le_of_ne (unitInterval.nonneg _) (fun e =>
      notStart i (congrArg (f i) e.symm))
    exact (p.early i j ne _ lt hj).not_ge hu
  have off : z ∉ ray f t i := by
    intro hit
    obtain ⟨u,rfl⟩ := hj
    have dist := p.inside hit
    by_cases eq : f j 0 = f i 0
    · rw [← eq] at dist
      obtain ⟨k,kn,hk⟩ := other j
      have lt : 0 < u := lt_of_le_of_ne (unitInterval.nonneg _) (fun e =>
        notStart j (congrArg (f j) e.symm))
      exact (p.outside j u (p.early j k kn _ lt hk)).not_ge dist
    linarith [p.separate j i eq u,p.positive]
  have c : IsClosed (f i '' Set.Iic (t i)) :=
    (isClosed_Iic.isCompact.image (A.cont i)).isClosed
  have d : IsClosed (ray f t i) := by
    rw [ray,segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  filter_upwards [c.isOpen_compl.mem_nhds early,d.isOpen_compl.mem_nhds off] with w a b
  constructor
  · rintro (h|⟨u,_,e⟩)
    · exact (b h).elim
    exact ⟨u,e⟩
  rintro ⟨u,rfl⟩
  exact Or.inr ⟨u,(show t i ≤ u from le_of_not_ge (fun h => a ⟨u,h,rfl⟩)),rfl⟩

end
end Harborth.Arc.Disks

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology Dart
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n)

def SameNear (E : Ordinary l m n) (z : Point) : Prop :=
  ∀ᶠ w in 𝓝 z, ∀ e, w ∈ Set.range (E.arc e) ↔ w ∈ Set.range (D.arc e)

theorem vertex_local (s : H l m n → unitInterval) (hs : ∀ i, 0 < s i) :
    ∃ r t, Ports D.half t r ∧ (∀ i, t i < s i) ∧
    ∃ E : Ordinary l m n, E.pos = D.pos ∧ (∀ e, Set.range (E.arc e) = D.updated t e) ∧
    E.cost = D.cost ∧ ∀ e d, e ≠ d → E.meetings e d = D.meetings e d ∧
      ∀ z ∈ D.meetings e d, D.SameNear E z := by
  obtain ⟨r,t,p,b,E,pos,u,eq,cost⟩ := D.vertex_disks s hs
  refine ⟨r,t,p,b,E,pos,u,cost,fun e d ne => ⟨eq e d ne,?_⟩⟩
  rintro z ⟨⟨ze,zd⟩,nv⟩
  have start (i) : z ≠ D.half i 0 := by
    rw [D.beginHalf]
    exact fun h => nv ⟨_,h.symm⟩
  have other (i : H l m n) : ∃ j, i ≠ j ∧ z ∈ Set.range (D.half j) := by
    obtain ⟨g,ng,hg⟩ : ∃ g, edge i ≠ g ∧ z ∈ Set.range (D.arc g) := by
      by_cases a : edge i = e
      · exact ⟨d,by rwa [a],zd⟩
      exact ⟨e,a,ze⟩
    rw [D.cover] at hg
    rcases hg with h|h
    · exact ⟨forward g,fun a => ng (by rw [a,edge_forward]),h⟩
    · exact ⟨flip (forward g),fun a => ng (by rw [a,edge_flip,edge_forward]),h⟩
  unfold SameNear
  filter_upwards [p.near D.arms start other] with w hw g
  rw [u,updated,D.cover]
  exact or_congr (hw _) (hw _)

#print axioms vertex_local
end
end Harborth.TripArc.Ordinary
