import OddTwoBoxes
import OddTwoLateDivide
import OddTwoLateDiag
import OddTwoLateHalf

namespace Harborth.EvenStage.OddTwo.Late
open Harborth.BasePaper.Spoke
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d i : ℕ}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
set_option maxHeartbeats 1800000

def Complete (J : Arr K a d) :=
  common D J ∧ ∀ B, div J B → Seed D r c B

def Advance (adj : Adjacency D.matrix) :=
  ∀ {i : ℕ} {J : Arr K a d}, cap (i+1) J → OrderOne.Shift.Alt4 J → cross D J →
    (D.along (root r c)).RowTrace (a:=a) adj (eval J) →
    Low (D.along (root r c)) J → Previous (D.along (root r c)) J →
    Boxes D r c J → Complete D r c J

variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
  (ind : D.JointIndependent) (ha : 3 ≤ a) (hd : 3 ≤ d)

include ho ind ha hd in
lemma exhausted (go : Advance D r c adj) (n : ℕ) {J : Arr K a d} (stop : 2*a < i+n)
    (cp : cap i J) (alt : OrderOne.Shift.Alt4 J) (cr : cross D J)
    (tr : (D.along (root r c)).RowTrace (a:=a) adj (eval J))
    (lo : Low (D.along (root r c)) J)
    (old : i=0 → Fits (D.along (root r c)) J) (done : Complete D r c J) : J = 0 := by
  induction n generalizing i J with
  | zero =>
    funext p q k l
    by_contra h
    have lim := (cp p q k l h).2.2.1.1
    omega
  | succ n ih =>
    have cl := closed_of_common (D.along (root r c)) adj tr done.1
    obtain ⟨B,dv,cb,sy⟩ := divide D ha hd cp alt.1 done.1
    have crossB : cross D B := by
      intro j t k b ne ab bit
      have z := cr j t k b ne ab bit
      rw [dv _ _ _ _,← CharTwo.sub_eq_add] at z
      exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (D.hx.ne ne))
    have altB : OrderOne.Shift.Alt4 B :=
      ⟨sy,diagonal D r c ha hd ho adj ind cb sy crossB dv cl.sq⟩
    have bx := boxes D r c B ha hd ind cb (done.2 B dv)
    have trB := trace_next D r c ha hd ho adj ind cb altB crossB dv bx old cl.sq
    have loB := low_next D r c ha cb dv lo
    have cm := go cb altB crossB trB loB ⟨J,dv,cl⟩ bx
    have z := ih (i:=i+1) (by omega) cb altB crossB trB loB (by omega) cm
    apply Extract.val_off
    intro u s v y _ _
    rw [← box_eval J,dv _ _ _ _,z]
    simp [eval,OrderOne.Shift.val]

include ho ind ha hd in
theorem descend_of_advance (go : Advance D r c adj) {J : Arr K a d}
    (fit : Fits (D.along (root r c)) J) (z : common D J)
    (prior : ∀ B, div J B → Seed D r c B) : J = 0 := by
  have tr := fit.row_trace ind ho adj (path_root r c) rfl (D.root_binary r c)
  exact exhausted D r c ho adj ind ha hd go (2*a+1) (by omega) (fits_cap _ fit)
    fit.alt fit.cross tr (low_start D r c ha fit) (fun _ => fit) ⟨z,prior⟩

#print axioms descend_of_advance
end
end Harborth.EvenStage.OddTwo.Late
