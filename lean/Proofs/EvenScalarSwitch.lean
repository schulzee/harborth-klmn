import EvenScalarAssembly
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section
variable {a d : ℕ} {K : Type} [Field K]

/-- Adjust a binary error table by its majority value at each ordered row pair. -/
theorem majority {F φ : Mask K (2*a) (2*d)} (h : Split φ F) (bin : Binary F) :
    ∃ (E : Mask K (2*a) (2*d)) (C : Fin (2*a) → Fin (2*a) → Finset (Fin (2*d))),
      Split φ E ∧ (∀ p q, (C p q).card ≤ d) ∧
      ∀ p q j, Changed E p q j → j ∈ C p q ∧ ∃ i, Changed F p q i := by
  classical
  obtain ⟨A,B,L,h⟩ := h
  let S (p q) := Finset.univ.filter fun j => F p q j ≠ 0
  let R (p q) : K := if (S p q).card ≤ d then 0 else 1
  refine ⟨fun p q j => F p q j - R p q,
    fun p q => if (S p q).card ≤ d then S p q else (S p q)ᶜ,
    ⟨fun p q => A p q + R p q,B,L,?_⟩,?_,?_⟩
  · intro p q j ne
    rw [h p q j ne]
    ring
  · intro p q
    dsimp only; split
    · assumption
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  intro p q j nz
  obtain ⟨ne,t⟩ := nz
  change F p q j - R p q ≠ 0 at t
  unfold R at t
  dsimp only; split
  next e =>
    rw [if_pos e,sub_zero] at t
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,j,ne,t⟩
  next e =>
    rw [if_neg e] at t
    have z : F p q j = 0 :=
      (mul_eq_zero.mp (show F p q j * (F p q j - 1) = 0 by
        rw [mul_sub,← sq,bin,mul_one,sub_self])).resolve_right t
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (S p q).card by omega)
    exact ⟨by simp [S,z],i,ne,(Finset.mem_filter.mp hi).2⟩

variable (T : Fin (2*a) → Fin (2*a) → K) (V : Fin (2*d) → Fin (2*d) → K)
  (F : Mask K (2*a) (2*d))

def switched : Pairing K (2*a) (2*d) :=
  fun p i q j => 1 + T p q + V i j + F p q j + F q p i

theorem switch_mask (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
    (e : D.matrix = switched T V F) : Split (OrderOne.Pmask D r t) F := by
  refine ⟨fun p q => 1 + T p q + F q p t,fun _ j => V t j,fun q j => - D.matrix r t q j,?_⟩
  intro p q j _
  unfold OrderOne.Pmask
  rw [e]
  unfold switched
  ring

theorem switch_orth : orthogonal (switched T V F) := by
  intro A C ha hc
  have v (p : Fin (2*a)) (i : Fin (2*d)) :
      (∑ q, ∑ j, switched T V F p i q j * C q j) = ∑ q, ∑ j, F p q j * C q j := by
    have z : (∑ q, ∑ j, V i j * C q j) = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hc.2,mul_zero,Finset.sum_const_zero]
    simp only [switched,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hc.1,
      mul_zero,zero_add,add_zero,z]
  unfold bil
  simp_rw [v]
  simp only [← Finset.sum_mul,ha.1,zero_mul,Finset.sum_const_zero]

#print axioms majority
#print axioms switch_mask
#print axioms switch_orth
end
end Harborth.EvenScalar.Grid
