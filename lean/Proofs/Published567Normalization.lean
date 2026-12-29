import Published567SharedCuts
import Published567CheaperRepeat
import Published567RepeatedGeometry

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c w : Point}

theorem repeated_cheaper (poly : D.Polygonal) (ne : e ≠ d)
    (hc : c ∈ D.meetings e d) (hw : w ∈ D.meetings e d) (cw : c ≠ w) : D.Cheaper := by
  obtain ⟨r,C,W,⟨x,y,oe,⟨a⟩⟩,⟨u,v,od,⟨b⟩⟩⟩ := shared_cuts poly ne hc hw cw
  obtain ⟨ap,aq,au,av⟩ := port_members a
  obtain ⟨bp,bq,bu,bv⟩ := port_members b
  obtain ⟨U,A,B,which,pa,pb,apart,ha,hb,both⟩ :=
    repeated_geometry a b C.pos W.pos
      (C.distinct ap bp a.first b.first) (C.distinct ap bq a.first b.second)
      (C.distinct aq bp a.second b.first) (C.distinct aq bq a.second b.second)
      (W.distinct au bu a.third b.third) (W.distinct au bv a.third b.fourth)
      (W.distinct av bu a.fourth b.third) (W.distinct av bv a.fourth b.fourth)
  have key : D.ClearRegion e d U ∧ ∃ z ∈ D.meetings e d, z ∈ U := by
    rcases which with rfl|rfl|rfl
    · exact ⟨C.region,c,hc,C.center⟩
    · exact ⟨W.region,w,hw,W.center⟩
    · exact ⟨C.region.union W.region,c,hc,.inl C.center⟩
  obtain ⟨reg,z,hz,center⟩ := key
  exact cheaper_oriented_repeat poly ne hz U center reg.alone reg.clear oe od pa pb apart ha hb both

theorem normalize (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z)) :
    ∃ G : Drawing l m n, TripArc.count G ≤ D.cost := by
  apply D.minimum_of_repeated axis
  intro E p i j sep z hz w hw zw
  have ne : i ≠ j := by rintro rfl; exact sep.1 rfl
  exact repeated_cheaper p ne hz hw zw

theorem cr_le_cost (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z)) :
    cr l m n ≤ D.cost := by
  obtain ⟨G,h⟩ := D.normalize axis
  exact (cr_le_count G).trans h

#print axioms repeated_cheaper
#print axioms normalize
#print axioms cr_le_cost
end Harborth.TripArc.Ordinary
