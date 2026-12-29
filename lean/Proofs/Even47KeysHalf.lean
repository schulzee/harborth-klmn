import Even47Keys
import Even47Half
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}

def supported (a d : ℕ) (e : Powers) := ∃ z, allowed a d e.u e.s e.v e.y z

theorem supported_W (h : J ∈ W D ha) : J ∈ spanOf (supported a d) := by
  refine Submodule.span_le.mpr ?_ h
  intro x hx
  change Atom D ha x at hx
  cases hx with
  | box z => apply base_in; exact ⟨.box,by simp only [allowed]; omega⟩
  | colL c f =>
    have := mem_Icc.mp c.property
    apply highC_in; intros; exact ⟨.colL c.val,by simp only [allowed]; omega⟩
  | rowL c f =>
    have := mem_Icc.mp c.property
    apply highR_in; intros; exact ⟨.rowL c.val,by simp only [allowed]; omega⟩
  | colR c f =>
    have := mem_Icc.mp c.property
    apply rev_span; apply highC_in; intros
    exact ⟨.colR c.val,by simp only [allowed,Powers.flip]; omega⟩
  | rowR c f =>
    have := mem_Icc.mp c.property
    apply rev_span; apply highR_in; intros
    exact ⟨.rowR c.val,by simp only [allowed,Powers.flip]; omega⟩

def keySide (a d : ℕ) (e : Powers) :=
  ∃ b, b ≤ min a d - 1 ∧ keyRange a d b e

theorem key_orientation {e : Powers} (he : supported a d e) :
    keySide a d e ∨ keySide a d e.flip := by
  obtain ⟨z,hz⟩ := he
  cases z with
  | box => left; refine ⟨0,by omega,?_⟩; unfold keyRange; simp only [allowed] at hz; omega
  | colL c | rowL c =>
    right; refine ⟨c,?_,?_⟩ <;> simp only [allowed,keyRange,Powers.flip] at * <;> omega
  | colR c | rowR c =>
    left; refine ⟨c,?_,?_⟩ <;> simp only [allowed,keyRange] at * <;> omega

theorem half_test {N : Slot a d} (h : J ∈ W D ha) (hn : N ∈ spanOf (keySide a d)) :
    H D (wz a d * J * N) = 0 := by
  induction hn using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,⟨b,_,hkey⟩,rfl⟩ := he
    exact key h hkey
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

#print axioms half_test
#print axioms key_orientation
def selectHalf (a d : ℕ) (e : Powers) :=
  keySide a d e ∧ (¬ keySide a d e.flip ∨ Nat.pair e.u e.s < Nat.pair e.v e.y)

theorem select_flip {e : Powers} (he : supported a d e) (hne : e.flip ≠ e) :
    selectHalf a d e.flip ↔ ¬ selectHalf a d e := by
  have h := key_orientation he
  have n : Nat.pair e.u e.s ≠ Nat.pair e.v e.y := by
    intro eq
    obtain ⟨hu,hs⟩ := Nat.pair_eq_pair.mp eq
    apply hne
    cases e
    simp only [Powers.flip,Powers.mk.injEq]
    exact ⟨hu.symm,hs.symm,hu,hs⟩
  unfold selectHalf
  change (keySide a d e.flip ∧ (¬ keySide a d e ∨ Nat.pair e.v e.y < Nat.pair e.u e.s)) ↔ _
  rcases lt_or_gt_of_ne n with hlt|hgt
  · simp only [hlt,not_lt_of_ge hlt.le]; tauto
  · simp only [hgt,not_lt_of_ge hgt.le]; tauto

theorem oriented (h : J ∈ W D ha) (S : Finset Powers) (f : Powers → K a d)
    (hs : ∀ e ∈ S, supported a d e)
    (alt : ∀ e ∈ S, e.flip ∈ S ∧ e.flip ≠ e ∧ f e.flip = f e) :
    ∃ T ⊆ S, (∀ e ∈ S, e.flip ∈ T ↔ e ∉ T) ∧
      let N : Slot a d := ∑ e ∈ T, f e • mono e
      N + rev N = ∑ e ∈ S, f e • mono e ∧ H D (wz a d * J * N) = 0 := by
  classical
  let T := S.filter (selectHalf a d)
  let N : Slot a d := ∑ e ∈ T, f e • mono e
  have ht (e : Powers) (he : e ∈ S) : e.flip ∈ T ↔ e ∉ T := by
    simp [T,he,(alt e he).1,select_flip (hs e he) (alt e he).2.1]
  refine ⟨T,filter_subset _ _,ht,?_,half_test h ?_⟩
  · change N + flipMap a d N = _
    have hr : flipMap a d N = ∑ e ∈ S with ¬selectHalf a d e, f e • mono e := by
      unfold N
      rw [map_sum]
      refine sum_bij' (fun e _ => e.flip) (fun e _ => e.flip) ?_ ?_
        (by intros; rfl) (by intros; rfl) ?_
      · intro e he
        have hh := (mem_filter.mp he).1
        have hflip := (alt e hh).1
        exact mem_filter.mpr ⟨hflip,fun t => (ht e hh).mp (mem_filter.mpr ⟨hflip,t⟩) he⟩
      · intro e he
        exact (ht e (mem_filter.mp he).1).mpr (fun t => (mem_filter.mp he).2 (mem_filter.mp t).2)
      · intro e he
        rw [map_smul,(alt e (mem_filter.mp he).1).2.2]
        exact congrArg (f e • ·) (rev_mono e)
    rw [hr]
    exact sum_filter_add_sum_filter_not S (selectHalf a d) _
  · apply Submodule.sum_mem
    intro e he
    exact Submodule.smul_mem _ _ (mon_mem e (mem_filter.mp he).2.1)

#print axioms supported_W
#print axioms oriented
end
end Harborth.Even47.Ordered
