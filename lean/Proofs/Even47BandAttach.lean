import Even47BandWires

/-! Numerical and topological assembly of the copied drawing. It remains
to supply endpoint pieces, with the pairwise local hit rule of L5.2. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Cut Harborth.Arc.Disks
open Harborth.Even47.Copy Harborth.Even47.Parity Filter Topology
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {U : D.asOrdinary.Sites}
  {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}
  {s : Wire l m n t → ℝ} {pos : Place (t*n) l m}

def core (A : ∀ e, Lanes M e) (s : Wire l m n t → ℝ) (i : Wire l m n t) :=
  (A (origin i)).family (s i)

def entrance (A : ∀ e, Lanes M e) (s : Wire l m n t → ℝ) (i : Wire l m n t) :=
  shift (D.arc (origin i) (start M (origin i))) (A (origin i)).first (s i)

def departure (A : ∀ e, Lanes M e) (s : Wire l m n t → ℝ) (i : Wire l m n t) :=
  shift (D.arc (origin i) (stop M (origin i))) (A (origin i)).last (s i)

def oldCost (D : Drawing l m n) (i j : Wire l m n t) := score D (origin i) (origin j)

lemma score_zero {e f : Edge l m n} (h : e = f ∨ D.asOrdinary.meetings e f = ∅) :
    score D e f = 0 := by
  apply if_neg
  intro m
  rcases h with h|h
  · subst f; exact m.1.1 rfl
  exact (Copy.hits_iff D e f |>.mp m).2.ne_empty h

lemma score_one {e f : Edge l m n} (h : e ≠ f ∧ (D.asOrdinary.meetings e f).Nonempty) :
    score D e f = 1 := by
  apply if_pos
  apply (Copy.hits_iff D e f).mpr
  refine ⟨?_,h.2⟩
  exact by_contra fun k => h.2.ne_empty (D.ordinary_reduced.clean e f h.1 k)

theorem core_events (h : System M A origin s)
    (free : ∀ i, Disjoint (core A s i) (Set.range pos)) :
    Events (Set.range pos) (core A s) (oldCost D) := by
  refine ⟨fun i => closed_polygon (h.paths i),?_,?_⟩
  · intro i j ne
    rcases h.hits i j ne with ⟨a,b⟩|⟨a,y,e,g⟩
    · exact .inl ⟨score_zero a,fun _ x z => (Set.disjoint_left.mp b x z).elim⟩
    have m := e.symm ▸ (Set.mem_singleton y)
    exact .inr ⟨score_one a,y,Set.disjoint_left.mp (free i) m.1,m.1,m.2,g,
      fun _ x z _ => Set.mem_singleton_iff.mp (e ▸ (Set.mem_inter x z))⟩
  intro i j q ij jq iq z a b c
  exact (Set.disjoint_left.mp (h.simple i j q ij iq jq) ⟨a,b⟩ c).elim

def caps (L R : Region l m n) (i : Edge l m n) := L i ∪ R i

/-- L and R are the two polygonal pieces joining the copied edge body
to the new vertex positions. No assumptions on intersections of bodies
occur here. -/
structure Attach (A : ∀ e, Lanes M e) (s : Wire l m n t → ℝ)
    (pos : Place (t*n) l m) (layout : Fin n → Layout l m) where
  L : Region (t*n) l m
  R : Region (t*n) l m
  inj : Function.Injective pos
  head : ∀ i, Polygon (pos (Upper.ends i).1) (entrance A s i) (L i)
  tail : ∀ i, Polygon (departure A s i) (pos (Upper.ends i).2) (R i)
  apart : ∀ i, Disjoint (L i) (R i)
  first : ∀ i, ∀ z ∈ L i, z ∈ core A s i → z = entrance A s i
  last : ∀ i, ∀ z ∈ core A s i, z ∈ R i → z = departure A s i
  free : NoVertices pos (caps L R)
  clear : ∀ i j, i ≠ j → Disjoint (core A s i) (caps L R j)
  localHits : Events (Set.range pos) (caps L R) (extra layout)

theorem attach_routes {layout : Fin n → Layout l m} (h : System M A origin s)
    (free : ∀ i, Disjoint (core A s i) (Set.range pos)) (a : Attach A s pos layout) :
    ∃ E : Drawing (t*n) l m, E.asOrdinary.StraightMeetings ∧ Routes D E layout := by
  have both := (core_events h free).combine a.localHits a.clear (fun i j _ => sparse D layout i j)
  have path (i) : Polygon (pos (Upper.ends i).1) (pos (Upper.ends i).2)
      (core A s i ∪ caps a.L a.R i) := by
    rw [caps,← Set.union_assoc,Set.union_comm (core A s i)]
    refine ((a.head i).join (h.paths i) (a.first i)).join (a.tail i) ?_
    rintro z (l|b) r
    · exact (Set.disjoint_left.mp (a.apart i) l r).elim
    exact a.last i z b r
  have safe : NoVertices pos (fun i => core A s i ∪ caps a.L a.R i) := by
    rintro i v l r (m|c)
    · exact Set.disjoint_left.mp (free i) m ⟨_,rfl⟩
    exact a.free i v l r c
  obtain ⟨E,st,k⟩ := build a.inj path safe both (independent D layout)
  exact ⟨E,st,routes D layout E k⟩

#print axioms attach_routes


theorem free_near {r : ℝ → Wire l m n t → ℝ} {p : ℝ → Place (t*n) l m}
    (small : ∀ i, Tendsto (fun a => r a i) (𝓝[>] 0) (𝓝 0))
    (near : ∀ v, Tendsto (fun a => p a v) (𝓝[>] 0) (𝓝 (D.pos (forget v)))) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, Disjoint (core A (r a) i) (Set.range (p a)) := by
  have single (i : Wire l m n t) (v : Upper.V (t*n) l m) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), p a v ∉ core A (r a) i := by
    obtain ⟨V,hV,dis⟩ := (A (origin i)).bundle.avoid (z:=D.pos (forget v))
      (fun h => body_safe M h ⟨forget v,rfl⟩)
    filter_upwards [(small i).eventually dis,(near v).eventually hV] with a d h
    exact Set.disjoint_left.mp d h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (single i)] with a e i
  apply Set.disjoint_left.mpr
  rintro x hx ⟨v,rfl⟩
  exact e i v hx

/-- Remaining geometric statement. For an appropriate rotation of the old
stars, construct only the two ends of each wire. Bodies, disjointness along
each old edge, crossing arrays and the global assembly are supplied above. -/
def Endpoints : Prop :=
  ∀ {l m n t : ℕ}, 0 < l → 0 < m → 0 < n → 0 < t →
    ∀ (D : Drawing l m n), D.asOrdinary.Polygonal → D.asOrdinary.StraightMeetings →
    ∀ {U : D.asOrdinary.Sites} (M : D.asOrdinary.Windows U), Chords M →
    ∀ A : (∀ e, Lanes M e), ∃ o : Fin n → Order l m,
    ∀ layout : Fin n → Layout l m, (∀ v, (layout v).o = o v) →
    ∃ (r : ℝ → Wire l m n t → ℝ) (p : ℝ → Place (t*n) l m),
      (∀ i, Tendsto (fun a => r a i) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ v, Tendsto (fun a => p a v) (𝓝[>] 0) (𝓝 (D.pos (forget v)))) ∧
      (∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → origin i = origin j → r a i ≠ r a j) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), Nonempty (Attach A (r a) (p a) layout)

theorem polygonalRouting_of_endpoints (ends : Endpoints) : PolygonalRouting := by
  intro l m n t hl hm hn ht D poly st
  obtain ⟨U,M,ch⟩ := choose_chords poly st
  let A := fun e => Classical.choice (lanes poly ch e)
  obtain ⟨o,h⟩ := ends hl hm hn ht D poly st M ch A
  refine ⟨o,?_⟩
  intro layout eq
  obtain ⟨r,p,small,near,sep,att⟩ := h layout eq
  obtain ⟨a,sys,free,⟨caps⟩⟩ := ((realizes D.ordinary_reduced ch A small sep).and
    ((free_near (A:=A) small near).and att)).exists
  exact attach_routes sys free caps

theorem localCopy_of_endpoints (ends : Endpoints) : LocalCopy Realized :=
  localCopy_of_polygonal (polygonalRouting_of_endpoints ends)

#print axioms free_near
#print axioms polygonalRouting_of_endpoints
#print axioms localCopy_of_endpoints
end
end Harborth.Even47.Band
