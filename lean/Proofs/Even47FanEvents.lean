import Even47FanSafe
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}

variable {ε : ℝ} {z : Point} {i j k : Wire l m n t}
  {v w : Fin n} {a b c : Fin t} {p q r : Port l m}

def tips (A : ∀ e, Lanes M e) (L : Fin n → Layout l m) (ε : ℝ) (i : Wire l m n t) :=
  cap A L ε i false ∪ cap A L ε i true

lemma mem_tips {d : Bool} (k : z ∈ cap A L ε i d) : z ∈ tips A L ε i := by
  cases d
  · exact .inl k
  exact .inr k

lemma one_end (k : z ∈ tips A L ε i) : ∃ d, z ∈ cap A L ε i d := by
  rcases k with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

lemma not_copy (h : z ∉ Set.range (move (t:=t) D ε)) :
    z ≠ copyPos D ε a v := fun k => h ⟨_,(move_copy D ε a v).trans k.symm⟩

lemma branch_ne (ne : branch p a v ≠ branch q b v) (eq : p = q) : a ≠ b := by
  subst q; rintro rfl; exact ne rfl

namespace Safe
variable (s : Safe A L ε t)
include s

lemma point (ne : i ≠ j) (hi : z ∈ tips A L ε i) (hj : z ∈ tips A L ε j)
    (k : z ∉ Set.range (move (t:=t) D ε)) :
    ∃ p a v, i = branch (l:=l) (m:=m) (n:=n) (t:=t) p a v ∧
      z ∈ Seg (copyPos D ε a v) (arm A L ε p a v) := by
  obtain ⟨d,m⟩ := one_end hi
  obtain ⟨e,g⟩ := one_end hj
  have c : copied i d := by_contra fun b => k (s.basic _ _ _ _ ne b z m g)
  obtain ⟨p,a,v,rfl,rfl⟩ := (copied_iff _ _).mp c
  exact ⟨p,a,v,rfl,by rwa [cap_branch] at m⟩

lemma same_site (hi : z ∈ Seg (copyPos D ε a v) (arm A L ε p a v))
    (hj : z ∈ Seg (copyPos D ε b w) (arm A L ε q b w)) : v = w := by
  rw [← cap_branch] at hi hj
  by_contra ne
  exact Set.disjoint_left.mp (s.separate (branch p a v) (branch q b w) (atC p) (atC q) (by
    rw [origin_branch,origin_branch,foot_old,foot_old]; simp [cVertex,ne])) hi hj

lemma no_cost (ne : i ≠ j) (zero : extra L i j = 0) (hi : z ∈ tips A L ε i)
    (hj : z ∈ tips A L ε j) : z ∈ Set.range (move (t:=t) D ε) := by
  by_contra k
  obtain ⟨p,a,v,rfl,m⟩ := s.point ne hi hj k
  obtain ⟨q,b,w,rfl,g⟩ := s.point ne.symm hj hi k
  obtain rfl := s.same_site m g
  have hit := ((s.reach p a v).hit (s.reach q b v) s.pos (branch_ne ne) m g (not_copy k)).2.1
  simp [extra,Layout.cell,hit] at zero

lemma triple (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (hi : z ∈ tips A L ε i)
    (hj : z ∈ tips A L ε j) (hk : z ∈ tips A L ε k) : z ∈ Set.range (move (t:=t) D ε) := by
  by_contra off
  obtain ⟨p,a,v,rfl,m⟩ := s.point ij hi hj off
  obtain ⟨q,b,w,rfl,g⟩ := s.point ij.symm hj hi off
  obtain ⟨r,c,u,rfl,f⟩ := s.point ik.symm hk hi off
  obtain rfl := s.same_site m g
  obtain rfl := s.same_site m f
  exact (s.reach p a v).triple (s.reach q b v) (s.reach r c v) s.pos
    (branch_ne ij) (branch_ne jk) (branch_ne ik) m g f (not_copy off) (not_copy off)

lemma apart (i : Wire l m n t) : Disjoint (cap A L ε i false) (cap A L ε i true) :=
  s.separate i i false true (foot_ne _)

lemma along (m : z ∈ Seg (copyPos D ε a v) (arm A L ε p a v)) :
    z ∈ tips A L ε (branch p a v) ∧ ∀ᶠ x in 𝓝 z,
      x ∈ tips A L ε (branch p a v) ↔ x ∈ Seg (copyPos D ε a v) (arm A L ε p a v) := by
  rw [← cap_branch] at m ⊢
  refine ⟨mem_tips m,?_⟩
  generalize atC p = d at m ⊢
  cases d
  · have f := Set.disjoint_left.mp (s.apart _) m
    have c : IsClosed (cap A L ε (branch p a v) true) := (seg_compact _ _).isClosed
    filter_upwards [c.isOpen_compl.mem_nhds f] with x k
    exact or_iff_left k
  have f := Set.disjoint_right.mp (s.apart _) m
  have c : IsClosed (cap A L ε (branch p a v) false) := (seg_compact _ _).isClosed
  filter_upwards [c.isOpen_compl.mem_nhds f] with x k
  exact or_iff_right k

lemma branch_point (ne : branch p a v ≠ j) (hi : z ∈ tips A L ε (branch p a v))
    (hj : z ∈ tips A L ε j) (k : z ∉ Set.range (move (t:=t) D ε)) :
    z ∈ Seg (copyPos D ε a v) (arm A L ε p a v) := by
  obtain ⟨q,b,w,e,h⟩ := s.point ne hi hj k
  have g := congrArg tag e
  simp only [tag_branch,Option.some.injEq,Prod.mk.injEq] at g
  obtain ⟨rfl,rfl,rfl⟩ := g
  exact h

lemma events : Events (Set.range (move (t:=t) D ε)) (tips (t:=t) A L ε) (extra L) := by
  refine ⟨fun _ => (seg_compact _ _).isClosed.union (seg_compact _ _).isClosed,?_,
    fun _ _ _ a b c _ x y z => s.triple a b c x y z⟩
  intro i j ne
  by_cases zero : extra L i j = 0
  · exact .inl ⟨zero,fun _ a b => s.no_cost ne zero a b⟩
  right
  rcases wires i with ⟨i,rfl⟩|⟨p,a,v,rfl⟩ <;> rcases wires j with ⟨j,rfl⟩|⟨q,b,w,rfl⟩ <;>
    simp [extra,Layout.cell] at zero
  obtain ⟨rfl,hit⟩ := zero
  obtain ⟨z,m,g,⟨x,y,u,w,c,near⟩,only⟩ := (s.reach p a v).cross (s.reach q b v) s.pos hit
  obtain ⟨i,r⟩ := s.along m.1
  obtain ⟨j,k⟩ := s.along g.1
  refine ⟨by simp [extra,Layout.cell,hit],z,?_,i,j,⟨x,y,u,w,c,?_⟩,?_⟩
  · rintro ⟨d,rfl⟩
    have e := s.free (branch p a v) (atC p) d (by rw [cap_branch]; exact m.1)
    exact m.2.1 (by rw [e,foot_branch,move_copy])
  · filter_upwards [near,r,k] with z a b d
    exact ⟨b.trans a.1,d.trans a.2⟩
  intro y a b k
  exact only y (s.branch_point ne a b k) (s.branch_point ne.symm b a k)

#print axioms events

def attach (s : Safe A L ε t) : Attach A (delta A L ε) (move (t:=t) D ε) L where
  L i := cap A L ε i false
  R i := cap A L ε i true
  inj := s.inj
  head i := Polygon.straight (s.proper i false)
  tail i := by
    rw [cap,Seg,segment_symm]
    exact Polygon.straight (s.proper i true).symm
  apart := s.apart
  first i z a b := (s.join i i false z b a).2
  last i z a b := (s.join i i true z a b).2
  free := by
    rintro i v a b (l|r)
    · exact a (s.free i false v l)
    exact b (s.free i true v r)
  clear := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro z a (l|r)
    · exact ne (s.join i j false z a l).1
    exact ne (s.join i j true z a r).1
  localHits := s.events

#print axioms attach
end Safe

