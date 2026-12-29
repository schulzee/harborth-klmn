import Even47StageRaise
import Even47StageBounds
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

structure Shape (i : ℕ) (J : Slot a d) : Prop where
  box : J ∈ spanOf (totalBox a d i)
  caps : ∀ x y, stage a d i x y (slice J x y)

theorem first_shape (h : J ∈ W D ha) : Shape 0 J := by
  classical
  constructor
  · refine Submodule.span_le.mpr ?_ (safe_W h)
    rintro _ ⟨e,he,rfl⟩
    exact mon_mem e ⟨he.1,he.2.1⟩
  intro x y m n nz
  change decode a d ⟨x,m,y,n⟩ J ≠ 0 at nz
  by_contra z
  apply nz
  clear nz
  replace h := supported_W h
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    rw [decode_mono _ _ he,if_neg]
    rintro rfl
    exact z he
  | zero => simp
  | add j k _ _ hj hk => rw [map_add,hj,hk,add_zero]
  | smul c j _ hj => rw [map_smul,hj,smul_zero]

theorem Shape.next (h : Shape i J) (hz : ∀ b p t, J b p t p = 0) :
    ∃ Q, Shape (i+1) Q ∧ J = wSlot a d * Q := by
  obtain ⟨Q,hQ,e⟩ := divide_row h.box
  have z : sameRow J = 0 := by funext b p t r; exact hz b r t
  rw [z,add_zero] at e
  refine ⟨Q,⟨hQ,?_⟩,e⟩
  intro x y
  have g := h.caps x y
  rw [e,raise_slice hQ] at g
  unfold stage
  rw [Function.iterate_succ_apply]
  exact g

def stageBox (a d i : ℕ) (e : Powers) :=
  totalBox a d i e ∧ e.u+e.y+3+i ≤ a+d ∧ e.s+e.v+3+i ≤ a+d ∧
  e.u+2 ≤ d+min a d ∧ e.v+2 ≤ d+min a d

theorem Shape.tight (h : Shape i J) : J ∈ spanOf (stageBox a d i) := by
  rw [← restore h.box]
  apply Submodule.sum_mem
  intro e _
  by_cases hz : decode a d e J = 0
  · rw [hz,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply mon_mem
  have g := (h.caps e.u e.v).bounds (s:=e.s) (y:=e.y) hz
  unfold stageBox totalBox
  omega

theorem Shape.safe_mem (h : Shape i J) : J ∈ spanOf (safe a d) := by
  refine Submodule.span_le.mpr ?_ h.tight
  rintro _ ⟨e,he,rfl⟩
  apply mon_mem
  unfold stageBox totalBox at he
  unfold safe; omega

#print axioms first_shape
#print axioms Shape.next
#print axioms Shape.tight
end
end Harborth.Even47.Ordered
