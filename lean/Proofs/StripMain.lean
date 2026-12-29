import StripLocal
import StripProbe
import StripMoment
import StripDiag
import StripEdge
import StripDescent
import StripSupport

/-! Card 120. Strip division on actual stars with generic grid slopes. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Harborth.Ribbon Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

open Harborth.Collision
variable [CharP K 2]
    (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (D : TripArc.Stars (2*a+1) (2*b+1) (2*(c+1)))
    (inj : Function.Injective (fun ij : Fin (2*a+1) × Fin (2*b+1) => L.s ij.1 / L.t ij.2))

include inj in
lemma contact_C {Q : Collision.Poly K} (sup : Support a b c Q)
    (sym : swapSlots Q = Q) (h : Contact L D (δC K * Q)) : Contact L D Q := by
  have diag := edge_diagonal L D sup h
  intro e d meet
  by_contra ne
  obtain ⟨k,x,y,rfl,rfl⟩ := off_star L D inj h diag ne meet
  apply ne
  refine star_moment L D k Q sup sym diag ?_ x y
  intro i j hi hj
  let U := univ.erase k
  have size : U.card = 2*c+1 := by simp [U]; omega
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s := U) (show c ≤ U.card by omega)
  have nk : k ∉ U := notMem_erase k _
  obtain ⟨g,hg,zg,gp⟩ := localized L k i hi T (fun z => nk (sub z)) (.inl card)
  obtain ⟨f,hf,zf,fp⟩ := localized L k j hj (U \ T)
    (fun z => nk (mem_sdiff.mp z).1) (.inr (by rw [card_sdiff_of_subset sub]; omega))
  refine local_sum L D inj h diag sup k _ _ hg hf ?_ gp fp
  intro t ht p q
  by_cases tT : t ∈ T
  · rw [zg t tT,zero_mul]
  · rw [zf t (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ht,mem_univ t⟩,tT⟩),mul_zero]

omit [CharP K 2] in
lemma sym_C : swapSlots (δC K) = δC K := by
  simp [δC,swapSlots,add_comm]

omit [CharP K 2] in
lemma nz_C : δC K ≠ 0 := by
  intro h
  have e := degree_C (K := K)
  rw [h] at e
  simp at e

include inj in
theorem down_C [Infinite K] (Q : Collision.Poly K) (h : Ker L D a b (c+1) (δC K * Q)) :
    Ker L D a b c Q := by
  have sup := (support_δC a b c Q).mp h.1
  have sym := h.2.1.1
  rw [map_mul,sym_C] at sym
  have s := mul_left_cancel₀ nz_C sym
  exact ⟨sup,alternating_of_edges L sup s (edge_diagonal L D sup h.2.2),
    contact_C L D inj sup s h.2.2⟩

include inj in
theorem criterion [Infinite K] :
    Joint L D a b (c+1) ↔ ∀ J, Ker L D a b (c+1) J →
      ∀ u v w, value J (u,w*u) (v,w*v) = 0 :=
  joint_iff_lines_C L D (down_C L D inj)

#print axioms down_C
#print axioms criterion
end
end Harborth.BasePaper.Pencil.Strip
