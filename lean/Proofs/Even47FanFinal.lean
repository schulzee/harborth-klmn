import Even47FanEvents
import Even47ParityFinal

/-! §5. The old stars are first straightened into the layout directions.
The offset of each middle strand is chosen to meet its translated endpoint ray.
A single positive scale works for every pair and triple. -/
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}

open Harborth.Even47.Parity

theorem guided_routes (t : ℕ) (poly : D.asOrdinary.Polygonal)
    (st : D.asOrdinary.StraightMeetings) (guide : Guided D.asOrdinary L) :
    ∃ E : Drawing (t*n) l m, E.asOrdinary.StraightMeetings ∧ Routes D E L := by
  obtain ⟨U,M,ch⟩ := choose_chords poly st
  let A := fun e => Classical.choice (lanes poly ch e)
  have sep : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j : Wire l m n t,
      i ≠ j → origin i = origin j → delta A L ε i ≠ delta A L ε j :=
    positive.mono fun _ he => distinct ch guide A he
  have sys := realizes D.ordinary_reduced ch A (small A L) sep
  have free := free_near (A:=A) (t:=t) (small A L) (near D)
  obtain ⟨ε,s,f,g⟩ := (sys.and (free.and (safe (t:=t) ch guide A))).exists
  exact attach_routes s f g.attach

theorem polygonalRouting : PolygonalRouting := by
  intro l m n t _ _ _ _ D poly st
  obtain ⟨d,s⟩ := spokes poly st
  obtain ⟨R,k⟩ := choose_disks s
  choose o rank using fun v => ranking (d v) (direction_inj (s v))
  refine ⟨o,?_⟩
  intro L eq
  let T : Twist D L := ⟨d,R,k,fun v => by rw [eq]; exact rank v⟩
  obtain ⟨B,p,r,g,h⟩ := Twist.precondition D T poly st
  obtain ⟨E,u,v⟩ := guided_routes t p r g
  refine ⟨E,u,?_,?_,?_⟩
  · intro i j
    rw [v.fixed,h]
  · intro i q k z
    rw [v.single,h]
  intro x y i j z w
  rw [v.stars,h]

theorem localCopy : LocalCopy Realized := localCopy_of_polygonal polygonalRouting

theorem both (bridge : GridBridge) (grid : OneGrid) : T1 ∧ T2 :=
  both_theorems localCopy bridge grid

#print axioms guided_routes
#print axioms polygonalRouting
#print axioms localCopy
#print axioms both
end
end Harborth.Even47.Fan

