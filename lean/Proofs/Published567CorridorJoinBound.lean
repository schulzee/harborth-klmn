import Published567CorridorJoinIterate
import Published567OrdinaryBound

/-! §2. Polygonalization and the lower bound with no chart hypothesis.
The initial cost counts every pairwise meeting away from the vertices;
nontransverse contacts can disappear at the chord step. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
variable {l m n : ℕ} (D : Ordinary l m n)

theorem lines_le_cost :
    ∃ F : Ordinary l m n, F.pos = D.pos ∧ F.cost ≤ D.cost ∧ F.LocalLines ∧
      ∀ i j, i ≠ j → ∀ z ∈ F.meetings i j, F.Straight i j z := by
  obtain ⟨r,t,p,_,E,pe,img,ce,_⟩ := D.vertex_local (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨F,pf,le,vf,straight⟩ := E.straighten_all
  have pos := pf.trans pe
  have germ : ∀ v, ∀ᶠ x in 𝓝 (D.pos v), ∀ e, x ∈ Set.range (F.arc e) ↔ x ∈ D.updated t e := by
    intro v
    rw [← pe]
    filter_upwards [vf v] with x hx e
    rw [← img e]
    exact hx e
  refine ⟨F,pos,le.trans ce.le,?_,straight⟩
  intro e i
  by_cases ep : i.val = 0 ∨ i.val = 1
  · exact vertex_lines p pos germ e i.val ep
  obtain ⟨d,ne,hit⟩ := (i.property.resolve_left (fun h => ep (.inl h))).resolve_left
    (fun h => ep (.inr h))
  have nv : F.arc e i.val ∉ Set.range F.pos := by
    rintro ⟨v,hv⟩
    by_cases a : v = (ends e).1
    · subst v
      exact ep (.inl (F.simple e (hv.symm.trans (F.start e).symm)))
    by_cases b : v = (ends e).2
    · subst v
      exact ep (.inr (F.simple e (hv.symm.trans (F.finish e).symm)))
    exact F.noVertex e v a b ⟨i.val,hv.symm⟩
  obtain ⟨a,b,c,d',_,near⟩ := straight e d ne _ ⟨⟨⟨i.val,rfl⟩,hit⟩,nv⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  exact ⟨V,op,mem,a,b,fun _ hx => (sub hx).1.mp⟩

theorem polygonize_le_cost :
    ∃ P : Ordinary l m n, P.Polygonal ∧ P.pos = D.pos ∧ P.cost ≤ D.cost := by
  obtain ⟨F,pos,le,lines,_⟩ := D.lines_le_cost
  obtain ⟨P,poly,p,c,_⟩ := polygonize_lines lines
  exact ⟨P,poly,p.trans pos,c.le.trans le⟩

theorem reduced_of_no_cheaper (h : D.Polygonal) (no : ¬ D.Cheaper) : D.Reduced := by
  constructor
  · intro e d ne sep
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => no (incident_cheaper h ne sep hz)
  · intro e d sep z hz w hw
    have ne : e ≠ d := by rintro rfl; exact sep.1 rfl
    exact by_contra fun zw => no (repeated_cheaper h ne hz hw zw)

theorem normalize_all : ∃ G : Drawing l m n, TripArc.count G ≤ D.cost := by
  obtain ⟨P,poly,_,cost⟩ := D.polygonize_le_cost
  obtain ⟨E,h,le,least⟩ := P.least_polygonal poly
  have no : ¬ E.Cheaper := by
    rintro ⟨R,hr,lt⟩
    exact lt.not_ge (least R hr)
  have reduced := E.reduced_of_no_cheaper h no
  exact ⟨E.toDrawing reduced,(E.count_toDrawing reduced).le.trans (le.trans cost)⟩

theorem cr_le_all : cr l m n ≤ D.cost := by
  obtain ⟨G,h⟩ := D.normalize_all
  exact (cr_le_count G).trans h

theorem fixed_lower_all (small : min l (min m n) ≤ 7) :
    Harborth.MainConjecture.H l m n ≤ D.cost := by
  rw [← (Headline.minima small).1]
  exact D.cr_le_all

#print axioms lines_le_cost
#print axioms polygonize_le_cost
#print axioms normalize_all
#print axioms cr_le_all
#print axioms fixed_lower_all
end Harborth.TripArc.Ordinary
