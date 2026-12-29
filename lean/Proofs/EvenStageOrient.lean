import EvenStageExpand

/-! Orientation of translated halves at stage zero and all successors. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Two
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {P : Table K d d}

def earlier (m : Pair a d) := m.1.1 < m.2.1 ∨ (m.1.1 = m.2.1 ∧ m.1.2 < m.2.2)

def chosen (i : ℕ) (m : Pair a d) := Orient i m ∧ (¬ Orient i m.swap ∨ earlier m)
open scoped Classical in
def orientHalf (i a : ℕ) (P : Table K d d) : Half K a d :=
  fun m => if chosen i m then arr a P m else 0

lemma Caps.either (cap : Caps a N P) (m : Pair a d) (ne : arr a P m ≠ 0) :
    Orient N m ∨ Orient N m.swap := by
  have c := cap m.1.1 m.1.2 m.2.1 m.2.2 ne
  by_cases z : N = 0
  · subst N
    have lo : caps 1 ((m.1.1.val:ℤ)-d+1) ((m.1.2.val:ℤ)-a+1)
        ((m.2.1.val:ℤ)-d+1) ((m.2.2.val:ℤ)-a+1) := by unfold caps; omega
    simp only [Orient,Prod.swap]
    rcases half lo (by omega) with ⟨k,hk,le,h⟩|⟨k,hk,le,h⟩
    · exact Or.inl ⟨k.toNat,by omega,by omega,by omega,by omega,by omega⟩
    · exact Or.inr ⟨k.toNat,by omega,by omega,by omega,by omega,by omega⟩
  simp only [Orient,if_neg z,Prod.swap]
  omega

lemma Caps.select (cap : Caps a N P) (alt : Alt P) (m : Pair a d) :
    arr a P m = orientHalf N a P m + orientHalf N a P m.swap := by
  classical
  have sym : arr a P m.swap = arr a P m := alt.1 _ _ _ _
  unfold orientHalf
  rw [sym]
  by_cases z : arr a P m = 0
  · simp [z]
  have dir := cap.either m z
  have neq : m.1 ≠ m.2 := by
    intro h
    apply z
    rw [arr,h]; exact alt.2 _ _
  have edge : earlier m ↔ ¬ earlier m.swap := by
    have dn : m.1.1 ≠ m.2.1 ∨ m.1.2 ≠ m.2.2 := by
      by_contra! h; exact neq (Prod.ext h.1 h.2)
    dsimp [earlier,Prod.swap]
    omega
  have comp : chosen N m ↔ ¬ chosen N m.swap := by
    simp only [chosen,Prod.swap_swap]
    tauto
  by_cases h : chosen N m
  · rw [if_pos h,if_neg (comp.mp h),add_zero]
  rw [if_neg h,if_pos (by by_contra k; exact h (comp.mpr k)),zero_add]

theorem Caps.rep (cap : Caps a N P) (alt : Alt P) :
    Represents (orientHalf N a P) (W P) ∧
    ∀ m, orientHalf N a P m ≠ 0 → Orient N m := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro m ne
    apply cap.good m
    intro z; simp [orientHalf,z] at ne
  · intro u s v y
    rw [cap.expansion,part_expand,part_expand]
    have eq : (∑ m, orientHalf N a P m * basis m v y u s) =
        ∑ m, orientHalf N a P m.swap * basis m u s v y := by
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun m => ?_
      simp [basis,mono]; ring_nf; simp
    rw [eq,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [cap.select alt,add_mul]
  · intro m ne
    by_contra z
    have no : ¬ chosen N m := fun h => z h.1
    simp [orientHalf,no] at ne

#print axioms Caps.rep
end
end Harborth.EvenStage.OrderOne

