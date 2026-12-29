import Published567Step

/-! §2. Make every meeting locally straight by finite induction.
The permutation records all moves of crossing points, including those
between incident edges and multiple crossings of a single pair. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n}

def Pending (D : Ordinary l m n) (z : Point) :=
  ∃ e d, e ≠ d ∧ z ∈ D.meetings e d ∧ Nonempty (Axis (D.arc e) (D.arc d) z)

def NormalizedAtMeetings (D : Ordinary l m n) :=
  ∃ (E : Ordinary l m n) (φ : Point ≃ Point), E.pos = D.pos ∧ E.cost = D.cost ∧
    (∀ v, D.SameNear E (D.pos v)) ∧
    (∀ e d, e ≠ d → E.meetings e d = φ '' D.meetings e d) ∧
    ∀ e d, e ≠ d → ∀ z ∈ E.meetings e d, E.Straight e d z

theorem iterate {S : Set Point} (fin : S.Finite) (todo : ∀ z ∈ S, D.Pending z)
    (done : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, z ∉ S → D.Straight e d z) :
    D.NormalizedAtMeetings := by
  classical
  induction S, fin using Set.Finite.induction_on generalizing D with
  | empty =>
    exact ⟨D,Equiv.refl _,rfl,rfl,fun _ => Eventually.of_forall fun _ _ => Iff.rfl,
      fun _ _ _ => by simp,fun e d ne z h => done e d ne z h (Set.notMem_empty _)⟩
  | @insert c S off _ ih =>
    obtain ⟨e,d,ne,hc,⟨A⟩⟩ := todo c (Set.mem_insert _ _)
    obtain ⟨w,E,pos,cost,vertex,perm,localStraight,stable⟩ := step ne hc A
    have next (z) (hz : z ∈ S) : E.Pending z := by
      obtain ⟨i,j,ij,hit,⟨B⟩⟩ := todo z (Set.mem_insert_of_mem _ hz)
      have nc : z ≠ c := by rintro rfl; exact off hz
      obtain ⟨hit',axis,_⟩ := (stable i j ij z hit nc).2.chart pos hit B
      exact ⟨i,j,ij,hit',axis⟩
    have ready (i j) (ij : i ≠ j) (z) (hit : z ∈ E.meetings i j) (notin : z ∉ S) :
        E.Straight i j z := by
      by_cases eq : z = w
      · subst z; exact localStraight i j ij hit
      rw [perm i j ij] at hit
      obtain ⟨x,hx,rfl⟩ := hit
      have nc : x ≠ c := by rintro rfl; exact eq (Equiv.swap_apply_left _ _)
      obtain ⟨nw,near⟩ := stable i j ij x hx nc
      rw [Equiv.swap_apply_of_ne_of_ne nc nw] at notin ⊢
      exact near.straight (done i j ij x hx (by simp [nc,notin]))
    obtain ⟨F,φ,pf,cf,vf,mf,straight⟩ := ih next ready
    refine ⟨F,(Equiv.swap c w).trans φ,pf.trans pos,cf.trans cost,?_,?_,straight⟩
    · intro v
      have h := vf v
      rw [pos] at h
      filter_upwards [vertex v,h] with x old new i
      exact (new i).trans (old i)
    · intro i j ij
      rw [mf i j ij,perm i j ij,Set.image_image]
      rfl

theorem all_crossings (D : Ordinary l m n)
    (axis : ∀ e d, e ≠ d → ∀ z ∈ D.meetings e d, Nonempty (Axis (D.arc e) (D.arc d) z)) :
    D.NormalizedAtMeetings := by
  let S := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), D.meetings i j
  have fin : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun ij => (D.finite i j ij).sdiff
  refine iterate fin ?_ ?_
  · intro z hz
    simp only [S,Set.mem_iUnion] at hz
    obtain ⟨i,j,ij,h⟩ := hz
    exact ⟨i,j,ij,h,axis i j ij z h⟩
  · intro i j ij z h off
    exact (off (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ij,h⟩⟩⟩)).elim

#print axioms iterate
#print axioms all_crossings
end
end Harborth.TripArc.Ordinary
