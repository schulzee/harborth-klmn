import Published567Separation
import Published567Reentry

/-! §2. A transverse chart has two local arcs through c, one across
the other. The chart coordinates need not straighten either arc.
Shrink the region where the two arcs may change, then apply plane
separation to the two paths with chords in this chart. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Harborth.EvenStage.RealTierGeometry
noncomputable section
variable {g f : unitInterval → Point} {c : Point} {r : ℝ} {U : Set Point}

structure Chart (g f : unitInterval → Point) (c : Point) where
  i : unitInterval
  j : unitInterval
  k : unitInterval
  l : unitInterval
  dom : Set Point
  op : IsOpen dom
  coord : Point → Point
  cont : ContinuousOn coord dom
  inj : Set.InjOn coord dom
  first : g '' Set.Icc i j ⊆ dom
  second : f '' Set.Icc k l ⊆ dom
  mid : c ∈ g '' Set.Ioo i j ∩ f '' Set.Ioo k l
  only : ∀ x ∈ g '' Set.Icc i j ∩ f '' Set.Icc k l, x = c
  hor : ∀ x ∈ f '' Set.Icc k l, (coord (g i)).1 < (coord x).1 ∧ (coord x).1 < (coord (g j)).1
  ver : ∀ x ∈ g '' Set.Icc i j, (coord (f k)).2 < (coord x).2 ∧ (coord x).2 < (coord (f l)).2

namespace Chart
variable (T : Chart g f c)

def rect (T : Chart g f c) : Set Point :=
  Set.Ioo (T.coord (g T.i)).1 (T.coord (g T.j)).1 ×ˢ
  Set.Ioo (T.coord (f T.k)).2 (T.coord (f T.l)).2

def core (T : Chart g f c) : Set Point :=
  (T.dom ∩ T.coord ⁻¹' T.rect) \
    (g '' (Set.Ioo T.i T.j)ᶜ ∪ f '' (Set.Ioo T.k T.l)ᶜ)

theorem core_open (cg : Continuous g) (cf : Continuous f) : IsOpen T.core :=
  (T.cont.isOpen_inter_preimage T.op (isOpen_Ioo.prod isOpen_Ioo)).sdiff
    (((isOpen_Ioo.isClosed_compl.isCompact.image cg).isClosed).union
      ((isOpen_Ioo.isClosed_compl.isCompact.image cf).isClosed))

theorem center (ig : Function.Injective g) (jf : Function.Injective f) : c ∈ T.core := by
  have a := Set.image_mono Set.Ioo_subset_Icc_self T.mid.1
  have b := Set.image_mono Set.Ioo_subset_Icc_self T.mid.2
  refine ⟨⟨T.first a,T.hor _ b,T.ver _ a⟩,?_⟩
  obtain ⟨⟨u,hu,e⟩,⟨v,hv,h⟩⟩ := T.mid
  rintro (⟨x,hx,eq⟩|⟨x,hx,eq⟩)
  · exact hx ((ig (e.trans eq.symm)) ▸ hu)
  · exact hx ((jf (h.trans eq.symm)) ▸ hv)

end Chart

/-- The revised path between the outer ports only uses points in the
inner disk or points on the old arc between those ports. -/
lemma Window.restrict (A : Window g c r U) (cg : Continuous g) (ig : Function.Injective g)
    {i j : unitInterval} (lo : i < A.a) (hi : A.b < j) :
    ∃ p : _root_.Path (g i) (g j), ∀ t, p t ∈ A.replace ∧
      (p t ∈ disk c r ∨ p t ∈ g '' Set.Icc i j) := by
  obtain ⟨s,_,es⟩ := piece cg ig lo
  obtain ⟨u,_,eu⟩ := line (ig.ne A.lt.ne)
  obtain ⟨v,_,ev⟩ := piece cg ig hi
  refine ⟨(s.trans u).trans v,?_⟩
  intro t
  generalize eq : ((s.trans u).trans v) t = x
  have mem : x ∈ Set.range ((s.trans u).trans v) := ⟨t,eq⟩
  rw [_root_.Path.trans_range,_root_.Path.trans_range,es,eu,ev] at mem
  rcases mem with (⟨w,hw,rfl⟩|mid)|⟨w,hw,rfl⟩
  · exact ⟨.inl (.inl ⟨w,⟨unitInterval.nonneg _,hw.2⟩,rfl⟩),.inr
      ⟨w,⟨hw.1,hw.2.trans (A.lt.trans hi).le⟩,rfl⟩⟩
  · refine ⟨.inl (.inr mid),?_⟩
    by_cases h : x ∈ disk c r
    · exact .inl h
    right
    rcases A.boundary ig mid h with h|h
    · exact ⟨_,⟨lo.le,(A.lt.trans hi).le⟩,h.symm⟩
    · exact ⟨_,⟨(lo.trans A.lt).le,hi.le⟩,h.symm⟩
  · exact ⟨.inr ⟨w,⟨hw.1,unitInterval.le_one _⟩,rfl⟩,.inr
      ⟨w,⟨(lo.trans A.lt).le.trans hw.1,hw.2⟩,rfl⟩⟩

theorem Chart.chords_meet (T : Chart g f c) (cg : Continuous g) (cf : Continuous f)
    (ig : Function.Injective g) (jf : Function.Injective f)
    (sub : U ⊆ T.core) (pr : 0 < r) (small : disk c r ⊆ U)
    (A : Contacts g c r U) (B : Contacts f c r U) :
    (A.window.chord ∩ B.window.chord).Nonempty := by
  have ga (t) (ht : t ∈ Set.Icc A.a A.b) : t ∈ Set.Ioo T.i T.j := by
    by_contra h
    exact (sub (A.localize _ ht)).2 (.inl ⟨t,h,rfl⟩)
  have fb (t) (ht : t ∈ Set.Icc B.a B.b) : t ∈ Set.Ioo T.k T.l := by
    by_contra h
    exact (sub (B.localize _ ht)).2 (.inr ⟨t,h,rfl⟩)
  obtain ⟨p,hp⟩ := A.window.restrict cg ig (ga _ ⟨le_rfl,A.lt.le⟩).1 (ga _ ⟨A.lt.le,le_rfl⟩).2
  obtain ⟨q,hq⟩ := B.window.restrict cf jf (fb _ ⟨le_rfl,B.lt.le⟩).1 (fb _ ⟨B.lt.le,le_rfl⟩).2
  have pd (t) : p t ∈ T.dom :=
    (hp t).2.elim (fun h => (sub (small h)).1.1) (fun h => T.first h)
  have qd (t) : q t ∈ T.dom :=
    (hq t).2.elim (fun h => (sub (small h)).1.1) (fun h => T.second h)
  have cp : Continuous (T.coord ∘ p) := T.cont.comp_continuous p.continuous pd
  have cq : Continuous (T.coord ∘ q) := T.cont.comp_continuous q.continuous qd
  obtain ⟨_,⟨s,rfl⟩,t,he⟩ := paths_meet cp cq (by
    intro u
    simp only [Function.comp_apply,p.source,p.target]
    exact (hq u).2.elim (fun h => (sub (small h)).1.2.1) (T.hor _)) (by
    intro u
    simp only [Function.comp_apply,q.source,q.target]
    exact (hp u).2.elim (fun h => (sub (small h)).1.2.2) (T.ver _))
  have same : q t = p s := T.inj (qd t) (pd s) he
  have h : p s ∈ disk c r := by
    by_contra off
    have orig := (hp s).2.resolve_left off
    have orig' := (hq t).2.resolve_left (by rwa [same])
    rw [same] at orig'
    apply off
    rw [T.only _ ⟨orig,orig'⟩]
    simpa [disk,square] using pow_pos pr 2
  exact ⟨p s,(A.window.within h).mp (hp s).1,(B.window.within h).mp (same ▸ (hq t).1)⟩

#print axioms Chart.core_open
#print axioms Chart.chords_meet
#print axioms Chart.center
#print axioms Window.restrict
end
end Harborth.Arc.Disks
