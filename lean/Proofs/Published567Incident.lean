import Published567PairedArms
import Published567IncidentGeometry
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n}

theorem common_end (h : ¬ Separate e d) :
    ∃ x y w, (ends e = (x,y) ∨ ends e = (y,x)) ∧
      (ends d = (x,w) ∨ ends d = (w,x)) := by
  unfold Separate at h
  generalize ends e = a, ends d = b at *
  obtain ⟨u,v⟩ := a
  obtain ⟨s,t⟩ := b
  simp only [not_and_or,not_not] at h
  rcases h with h|h|h|h
  · exact ⟨u,v,t,.inl rfl,.inl (Prod.ext h.symm rfl)⟩
  · exact ⟨u,v,s,.inl rfl,.inr (Prod.ext rfl h.symm)⟩
  · exact ⟨v,u,t,.inr rfl,.inl (Prod.ext h.symm rfl)⟩
  · exact ⟨v,u,s,.inr rfl,.inr (Prod.ext rfl h.symm)⟩

theorem oriented_image (poly : D.Polygonal) {x y : V l m n}
    (o : ends e = (x,y) ∨ ends e = (y,x)) :
    Polygon (D.pos x) (D.pos y) (Set.range (D.arc e)) := by
  have p := poly e
  rcases o with h|h <;> rw [h] at p
  · exact p
  · exact p.reverse

theorem incident_cheaper (poly : D.Polygonal) (ne : e ≠ d) (h : ¬ Separate e d)
    {z : Point} (hit : z ∈ D.meetings e d) : D.Cheaper := by
  obtain ⟨x,y,w,oe,od⟩ := common_end h
  obtain ⟨r,center,_,alone,nv,a,b,pp,pq,qp,qq⟩ :=
    paired_arms ne hit (oriented_image poly oe) (oriented_image poly od)
      isOpen_univ (Set.mem_univ z)
  obtain ⟨A,B,pa,pb,ha,hb,apart,_,both⟩ := incident_geometry a b pp pq qp qq
  exact cheaper_oriented poly ne hit _ center alone nv oe od pa pb apart ha hb both

theorem minimum_of_repeated (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z))
    (repeatHit : ∀ E : Ordinary l m n, E.Polygonal → ∀ e d, Separate e d →
      ∀ z ∈ E.meetings e d, ∀ w ∈ E.meetings e d, z ≠ w → E.Cheaper) :
    ∃ G : Drawing l m n, TripArc.count G ≤ D.cost :=
  D.minimum axis (fun _ p _ _ ne h _ hit => incident_cheaper p ne h hit) repeatHit

#print axioms incident_cheaper
#print axioms minimum_of_repeated
end Harborth.TripArc.Ordinary
