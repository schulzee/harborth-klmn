import Even47ParityRatio
import Even47Reduction
import Published567CorridorJoinAttained
import TripCut
import TripPerm

/-! Concrete crossing numbers and the drawing inputs to Theorems 1 and 2.
The six counts are derived from actual edge-pair intersections. -/
namespace Harborth.Even47.Parity
open Harborth.MainConjecture Harborth.TripArc Harborth.TripArc.Cut
noncomputable section
variable {l m n x y M : ℕ}

def six (D : Drawing l m n) : Six :=
  ⟨Bip.count (ab.draw D), Bip.count (ca.draw D), Bip.count (bc.draw D),
    block D ab ca, block D ab bc, block D bc ca⟩

theorem block_symm {a b c d : ℕ} (D : Drawing l m n)
    (C : Cut l m n a b) (R : Cut l m n c d) : block D C R = block D R C := by
  unfold block
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => score_symm D _ _

theorem six_total (D : Drawing l m n) : (six D).total = count D := by
  have h := decompose D
  rw [← double D ab, ← double D bc, ← double D ca, block_symm D bc ab,
    block_symm D ca ab, block_symm D ca bc] at h
  simp only [Six.total,six]
  omega

/-- The ordinary minimum is attained with exactly these local regularity conditions.
The positive sizes keep LocalCopy restricted to the domain in §5. -/
def Realized (l m n : ℕ) (w : Six) : Prop :=
  0 < l ∧ 0 < m ∧ 0 < n ∧
    ∃ D : Drawing l m n, D.asOrdinary.StraightMeetings ∧ six D = w

theorem realized_min (a : 0 < l) (b : 0 < m) (c : 0 < n) :
    ∃ w, Realized l m n w ∧ w.total = cr l m n := by
  obtain ⟨D,r,st,eq⟩ := Ordinary.attained_straight l m n
  refine ⟨six (D.toDrawing r),⟨a,b,c,D.toDrawing r,st,rfl⟩,?_⟩
  rw [six_total,D.count_toDrawing r,eq]

theorem cr_le_realized {w : Six} (h : Realized l m n w) : (cr l m n:ℤ) ≤ w.total := by
  obtain ⟨_,_,_,D,_,rfl⟩ := h
  rw [six_total]
  exact_mod_cast cr_le_count D

theorem cr_reorder (p : Reorder x y M l m n) : cr l m n = cr x y M := by
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · rw [cr_rev l m n, cr_swap n m l, cr_rev m n l]
  · exact cr_swap _ _ _
  · rw [cr_swap l m n, cr_rev m l n]
  · rw [cr_rev l m n, cr_swap n m l]
  · exact cr_rev _ _ _

theorem bipartite_lower (x y M : ℕ) : z (x+y)*z (2*(M/2)) ≤ cr x y M := by
  have mono : z (2*(M/2)) ≤ z M := by
    unfold z
    exact Nat.mul_le_mul (by omega) (by omega)
  have h := (cut_plus_pair x y M).2.2
  unfold Z at h
  rw [Nat.mul_comm (z M)] at h
  exact (Nat.mul_le_mul_left _ mono).trans ((Nat.le_add_right _ _).trans h)

/-- Drawing-to-table conclusion needed from §2 and P4.12, before any scaling. -/
def GridBridge : Prop :=
  ∀ a d h : ℕ, 2 ≤ a → 2 ≤ d → 2 ≤ h →
    ∀ D : Drawing (2*a) (2*d) (2*h), D.asOrdinary.StraightMeetings →
      ∃ R : B1 a d, 2*excess R - twiceSigma R ≤ 2*((count D:ℤ)-H (2*a) (2*d) (2*h))

#print axioms six_total
#print axioms realized_min
#print axioms bipartite_lower
end
end Harborth.Even47.Parity

namespace Harborth.Even47.Parity
open Harborth.MainConjecture Harborth.TripArc
noncomputable section
variable {l m n x y M : ℕ}

theorem even_lower (copies : LocalCopy Realized) (bridge : GridBridge) (grid : OneGrid)
    (a d h : ℕ) (w : Six) (hw : Realized (2*a) (2*d) (2*h) w) :
    (H (2*a) (2*d) (2*h):ℤ) ≤ w.total := by
  have ha : 0 < a := by have := hw.1; omega
  have hd : 0 < d := by have := hw.2.1; omega
  have hh : 0 < h := by have := hw.2.2.1; omega
  apply sub_nonneg.mp
  apply even_gap_of_tables grid a d ha hd
  intro t ht
  have u := copy_all copies hw (show 1 ≤ t by omega)
  have e := scaling w _ _ _ t (eps_two a) (eps_two d) (eps_two h)
  rw [Nat.mul_left_comm t 2 a,Nat.mul_left_comm t 2 d,Nat.mul_left_comm t 2 h] at u e
  obtain ⟨_,_,_,D,st,eq⟩ := u
  obtain ⟨R,b⟩ := bridge (t*a) (t*d) (t*h) (by nlinarith) (by nlinarith) (by nlinarith) D st
  rw [← eq,six_total] at e
  rw [e,← mul_assoc] at b
  exact ⟨R,b⟩

/-- Theorem 1, including arbitrary ordinary drawings, with their actual meeting cost. -/
def T1 : Prop :=
  ∀ a d h : ℕ, 0 < a → 0 < d → 0 < h →
    (∀ D : Ordinary (2*a) (2*d) (2*h), H (2*a) (2*d) (2*h) ≤ D.cost) ∧
    cr (2*a) (2*d) (2*h) = H (2*a) (2*d) (2*h) ∧
    Upper.rectilinear (2*a) (2*d) (2*h) = H (2*a) (2*d) (2*h)

theorem theorem_one (copies : LocalCopy Realized) (bridge : GridBridge) (grid : OneGrid) :
    T1 := by
  intro a d h ha hd hh
  obtain ⟨w,hw,eq⟩ := realized_min (by omega : 0 < 2*a) (by omega : 0 < 2*d) (by omega : 0 < 2*h)
  have lo := even_lower copies bridge grid a d h w hw
  rw [eq] at lo
  have low : H (2*a) (2*d) (2*h) ≤ cr (2*a) (2*d) (2*h) := by exact_mod_cast lo
  exact ⟨fun D => low.trans D.cr_le_all, le_antisymm (cr_le_H ..) low,
    le_antisymm (Upper.rectilinear_le ..) (low.trans (cr_le_rectilinear ..))⟩

theorem drawing_inputs (copies : LocalCopy Realized) (even : T1)
    (xp : 0 < x) (xy : x ≤ y) (ym : y ≤ M) :
    Inputs x y M (cr x y M) (Upper.rectilinear x y M) := by
  apply inputs_of_even copies _ xy ym _ (Upper.rectilinear_le ..) (cr_le_rectilinear ..)
    (fun _ => bipartite_lower ..)
  · intro a d h w hw
    have pa := hw.1
    have pd := hw.2.1
    have ph := hw.2.2.1
    rw [← (even a d h (by omega) (by omega) (by omega)).2.1]
    exact cr_le_realized hw
  · intro l m n p
    have s : 0 < l ∧ 0 < m ∧ 0 < n := by
      rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    rw [← cr_reorder p]
    exact realized_min s.1 s.2.1 s.2.2

#print axioms even_lower
#print axioms theorem_one
#print axioms drawing_inputs
end
end Harborth.Even47.Parity
