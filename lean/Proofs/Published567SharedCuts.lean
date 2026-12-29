import Published567ClearDisk
import Published567DoubleArms
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c w : Point}

def CutAt (D : Ordinary l m n) (e : Edge l m n) (c w : Point) (r : ℝ) :=
  ∃ x y, (ends e = (x,y) ∨ ends e = (y,x)) ∧
    Nonempty (DoubleArms (D.pos x) (D.pos y) c w (Set.range (D.arc e)) r r)

theorem cut_at (poly : D.Polygonal) (hc : c ∈ Set.range (D.arc e))
    (hw : w ∈ Set.range (D.arc e)) (nc : c ∉ Set.range D.pos)
    (nw : w ∉ Set.range D.pos) (ne : c ≠ w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → D.CutAt e c w r := by
  have cv (i) : D.pos i ≠ c := fun eq => nc ⟨i,eq⟩
  have wv (i) : D.pos i ≠ w := fun eq => nw ⟨i,eq⟩
  obtain ⟨δ,pos,h⟩ := (poly e).double_arms hc hw (cv _) (cv _).symm (wv _) (wv _).symm ne
  refine ⟨δ,pos,fun r pr hr => ?_⟩
  rcases h r r pr hr pr hr with f|f
  · exact ⟨_,_,.inl rfl,f⟩
  · exact ⟨_,_,.inr rfl,f⟩

theorem shared_cuts (poly : D.Polygonal) (ne : e ≠ d) (hc : c ∈ D.meetings e d)
    (hw : w ∈ D.meetings e d) (cw : c ≠ w) :
    ∃ r, D.ClearDisk e d c r ∧ D.ClearDisk e d w r ∧ D.CutAt e c w r ∧ D.CutAt d c w r := by
  obtain ⟨α,pa,a⟩ := clear_disk ne hc
  obtain ⟨β,pb,b⟩ := clear_disk ne hw
  obtain ⟨δ,pδ,f⟩ := cut_at poly hc.1.1 hw.1.1 hc.2 hw.2 cw
  obtain ⟨ε,pε,g⟩ := cut_at poly hc.1.2 hw.1.2 hc.2 hw.2 cw
  obtain ⟨r,pr,hr⟩ := exists_between (lt_min (lt_min pa pb) (lt_min pδ pε))
  simp only [lt_min_iff] at hr
  exact ⟨r,a r pr hr.1.1,b r pr hr.1.2,f r pr hr.2.1,g r pr hr.2.2⟩

#print axioms shared_cuts
end Harborth.TripArc.Ordinary
