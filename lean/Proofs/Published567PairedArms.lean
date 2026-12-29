import Published567Arms
import Published567CheaperTwo
import Published567Isolation

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point}

theorem paired_arms (ne : e ≠ d) (hit : c ∈ D.meetings e d)
    {x y v w : V l m n}
    (p : Polygon (D.pos x) (D.pos y) (Set.range (D.arc e)))
    (q : Polygon (D.pos v) (D.pos w) (Set.range (D.arc d)))
    {V : Set Point} (op : IsOpen V) (mem : c ∈ V) :
    ∃ r : ℝ, c ∈ disk c r ∧ disk c r ⊆ V ∧
      (∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) (disk c r)) ∧
      Disjoint (Set.range D.pos) (disk c r) ∧
      ∃ (a : ArmsAt (D.pos x) (D.pos y) c (Set.range (D.arc e)) r)
        (b : ArmsAt (D.pos v) (D.pos w) c (Set.range (D.arc d)) r),
        a.p ≠ b.p ∧ a.p ≠ b.q ∧ a.q ≠ b.p ∧ a.q ≠ b.q := by
  obtain ⟨U,sub,iso⟩ := isolate_meeting ne hit op mem
  have nv (i) : D.pos i ≠ c := fun h => hit.2 ⟨i,h⟩
  obtain ⟨α,pa,arm⟩ := p.arms hit.1.1 (nv x) (nv y).symm
  obtain ⟨β,pb,leg⟩ := q.arms hit.1.2 (nv v) (nv w).symm
  obtain ⟨δ,pδ,h⟩ := iso.last_contacts
  obtain ⟨r,pr,hr⟩ := exists_between (lt_min pδ (lt_min pa pb))
  obtain ⟨rd,ra,rb⟩ := (lt_min_iff.mp hr).imp_right lt_min_iff.mp
  have incl := (h r pr rd).1
  have small : disk c r ⊆ U := fun u hx => incl (show square c u ≤ r^2 from (show square c u < r^2 from hx).le)
  have cc : square c c < r^2 := by simpa [square] using pow_pos pr 2
  obtain ⟨a⟩ := arm r pr ra
  obtain ⟨b⟩ := leg r pr rb
  refine ⟨r,cc,small.trans sub,fun i ie id => (iso.alone i ie id).mono_right small,
    Set.disjoint_left.mpr ?_,a,b,?_⟩
  · rintro _ ⟨i,rfl⟩ hv
    exact iso.clear i (small hv)
  have diff (s t : Point) (hs : s ∈ ({a.p,a.q} : Set Point))
      (ht : t ∈ ({b.p,b.q} : Set Point)) : s ≠ t := by
    rw [← a.ports] at hs
    rw [← b.ports] at ht
    rintro rfl
    have eq : square c s = r^2 := hs.2
    have sc := (iso.only s (incl eq.le)).mp ⟨hs.1,ht.1⟩
    exact cc.ne (sc ▸ eq)
  exact ⟨diff _ _ (by simp) (by simp),diff _ _ (by simp) (by simp),
    diff _ _ (by simp) (by simp),diff _ _ (by simp) (by simp)⟩

#print axioms paired_arms
end Harborth.TripArc.Ordinary
