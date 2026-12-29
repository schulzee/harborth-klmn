import TwoEven47GridColumn
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Harborth.EvenScalar Harborth.Paper2
/-- Lemma 7.1. The diagonal vanishes on the whole grid. -/
theorem diagonal (h : J ∈ spanOf (support a d)) (hv : Vanish D J)
    (ht : target D (wz a d * J * rev J) = 0) (i : A d) (p : A a) :
    J i p i p = 0 := by
  obtain ⟨δ,hδ⟩ := velocity (fun v : T a d ⊕ T a d =>
    if Sum.inl (Sum.inr i) = v then 1 else 0)
  obtain ⟨η,hη⟩ := velocity (fun v : T a d ⊕ T a d =>
    if Sum.inl (Sum.inl p) = v then 1 else 0)
  have du (j : A d) : δ (u j) = if i = j then 1 else 0 := by
    change δ (variableNode (.inl (.inr j))) = _
    simp [hδ]
  have ds (r : A a) : δ (s r) = 0 := by
    change δ (variableNode (.inl (.inl r))) = _
    simp [hδ]
  have es (r : A a) : η (s r) = if p = r then 1 else 0 := by
    change η (variableNode (.inl (.inl r))) = _
    simp [hη]
  have z := half_mask D h
  rw [ht, column h hv] at z
  have e := congrArg δ z
  simp only [map_sum,map_zero,velocity_mul δ,d_sq,du,ds,mul_zero,zero_add,add_zero,sum_const_zero,
    mul_ite,mul_one,Finset.sum_ite_eq,mem_univ,if_true] at e
  have t := congrArg η e
  simp only [map_sum,map_zero,velocity_mul η,d_sq,es,mul_zero,zero_add,add_zero,
    mul_ite,mul_one,Finset.sum_ite_eq,mem_univ,if_true] at t
  simpa [weight_nonzero u_injective,weight_nonzero s_injective] using t

#print axioms diagonal
end
end Harborth.TwoEven47.Grid
