import TwoEven47GridTestsA
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def before (a d j i : ℕ) (e : Powers) :=
  ShapeA a d j i e ∨ (i = 0 ∧ deltaA a d e)

theorem X_shaped (i : ℕ) (v : Small a d j) (hd : 0 < d) : X a d j v ∈ spanOf (ShapeA a d j i) := by
  have h := p_mem v
  change powT a d * Special.P a d j v ∈ _
  generalize Special.P a d j v = f at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold pbox at he
    have eq : powT a d * mono e = mono ⟨e.u,e.s,d-1,e.y⟩ := by
      funext i p q r
      simp only [powT,Pi.mul_apply,mono,he.2.2.2,pow_zero]; ring
    rw [eq]; apply mon_mem; simp only [ShapeA]; omega
  | zero => simp
  | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
  | smul c _ _ t => rw [mul_smul_comm]; exact Submodule.smul_mem _ c t


theorem before_mem (P : Coeff a d j) (hj : 0 < j) (hd : 0 < d) (i : ℕ) (hi : i ≤ j) :
    raw P i ∈ spanOf (before a d j i) := by
  unfold raw kappa first
  refine Submodule.add_mem _ (Grid.lift_span (fun _ => Or.inl) (X_shaped i _ hd))
    (Grid.lift_span ?_ (second_mem P (j-i)))
  simp only [shiftBox,before,ShapeA,deltaA];intros;omega

def trim (a d i : ℕ) : Slot a d →ₗ[K a d] Slot a d :=
  if i = 0 then Grid.select a d (fun e => e.s+2 ≤ a) else LinearMap.id

theorem trimmed_memA {J : Slot a d} {i : ℕ} (h : J ∈ spanOf (before a d j i)) :
    trim a d i J ∈ spanOf (ShapeA a d j i) ∧ J + trim a d i J ∈ spanOf (deltaA a d) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    have hs : Grid.support a d e := by
      simp only [Grid.support,before,ShapeA,deltaA] at *;omega
    rcases he with g|⟨rfl,g⟩
    · have eq : trim a d i (mono e) = mono e := by
        unfold trim;split
        · rw [Grid.select_mono hs,if_pos (by unfold ShapeA at g;omega)]
        rfl
      rw [eq,twice]
      exact ⟨mon_mem _ g,Submodule.zero_mem _⟩
    rw [trim,if_pos rfl,Grid.select_mono hs,if_neg (by unfold deltaA at g;omega),add_zero]
    exact ⟨Submodule.zero_mem _,mon_mem _ g⟩
  | zero => simp
  | add _ _ _ _ x y =>
    rw [map_add,add_add_add_comm]
    exact ⟨Submodule.add_mem _ x.1 y.1,Submodule.add_mem _ x.2 y.2⟩
  | smul c _ _ t =>
    rw [map_smul,← smul_add]
    exact ⟨Submodule.smul_mem _ c t.1,Submodule.smul_mem _ c t.2⟩

#print axioms trimmed_memA
end
end Harborth.TwoEven47.Positive
