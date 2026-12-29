import EvenScalarProducts
import EvenScalarCard
namespace Harborth.EvenScalar.Grid
open Harborth.EvenStage Harborth.EvenStage.OrderTwo
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : EvenScalar.Coeff K}

def entry (J : EvenScalar.Coeff K) (m : Pair a d) :=
  J m.1.1 m.1.2 m.2.1 m.2.2

def ltSlot (m : Pair a d) :=
  m.1.1 < m.2.1 ∨ (m.1.1 = m.2.1 ∧ m.1.2 < m.2.2)

theorem expand_poly (J : EvenScalar.Coeff K) (u x v y : K) :
    poly a d J u x v y = ∑ m : Pair a d, entry J m * basis m u x v y := by
  simp only [poly,EvenScalar.part,Fintype.sum_prod_type,EvenScalar.term,entry,basis,mono,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => by ring

theorem select_half (s : StageCaps a d i J) (ex : Exchange J)
    (F : EvenScalar.Coeff K)
    (ok : ∀ m : Pair a d, entry J m ≠ 0 → keyValue F m = 0 ∨ keyValue F m.swap = 0) :
    ∃ A : Half K a d, Represents A (poly a d J) ∧
      ∀ m, A m ≠ 0 → keyValue F m = 0 := by
  classical
  let A : Half K a d := fun m =>
    if keyValue F m = 0 ∧ (keyValue F m.swap ≠ 0 ∨ ltSlot m) then entry J m else 0
  have nz (m) (h : A m ≠ 0) : entry J m ≠ 0 ∧ keyValue F m = 0 := by
    unfold A at h; split at h
    next t => exact ⟨h,t.1⟩
    contradiction
  have eq (m : Pair a d) : entry J m = A m + A m.swap := by
    have sym : entry J m.swap = entry J m := ex.1 _ _ _ _
    by_cases z : entry J m = 0
    · simp [A,sym,z]
    have ord : ltSlot m ∨ ltSlot m.swap := by
      by_contra h
      have p : m.1.1 = m.2.1 := by unfold ltSlot at h; simp only [Prod.swap] at h; omega
      have q : m.1.2 = m.2.2 := by unfold ltSlot at h; simp only [Prod.swap] at h; omega
      exact z (by unfold entry; rw [p,q,ex.2])
    have neq : ltSlot m → ¬ ltSlot m.swap := by unfold ltSlot; simp only [Prod.swap]; omega
    have := ok m z
    simp only [A,sym,Prod.swap_swap]
    split_ifs <;> first | rfl | simp
    all_goals tauto
  refine ⟨A,⟨?_,?_⟩,fun m h => (nz m h).2⟩
  · intro m h
    have cap := s _ _ _ _ (nz m h).1
    unfold good; omega
  intro u x v y
  rw [expand_poly,part_expand,part_expand,
    ← Equiv.sum_comp (Equiv.prodComm _ _) (fun m : Pair a d => A m * basis m v y u x),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [eq]
  simp only [Equiv.prodComm_apply,basis,mono,Prod.swap]
  ring

variable [CharP K 2]
theorem tier_selection {F : EvenScalar.Coeff K} (keys : AllTiers a d F)
    (s : Supported a d J) (m : Pair a d) (nz : entry J m ≠ 0) :
    keyValue F m = 0 ∨ keyValue F m.swap = 0 := by
  have aux (w : Pair a d) (h : tier 2 ((w.1.1.val:ℤ)-d+1) ((w.1.2.val:ℤ)-a+1)
      ((w.2.1.val:ℤ)-d+1) ((w.2.2.val:ℤ)-a+1)) : keyValue F w = 0 := by
    obtain ⟨c,hc,cl,x,y,z,t⟩ := h
    have e := keys c.toNat (by omega) w.1.1 (by omega) w.2.1 (by omega)
      w.1.2 (by omega) w.2.2 (by omega)
    unfold keyValue gap
    rw [add_add_add_comm,e,CharTwo.add_self_eq_zero]
  exact (EvenStage.half (s _ _ _ _ nz).1 (by omega)).imp (aux m) (aux m.swap)

#print axioms select_half
#print axioms tier_selection
end
end Harborth.EvenScalar.Grid
