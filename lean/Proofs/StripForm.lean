import StripMain
import StripFormLocal
import StripFormMoment

/-! Card 120, Theorems 1 and 8(C), abstract forms with a total order at C. -/
namespace Harborth.BasePaper.Pencil.Strip.Radial
open Harborth.Collision Finset MvPolynomial
noncomputable section
variable {K : Type} [Field K] {a b c : ℕ}
    (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (D : Parallel.Form K (2*a+1) (2*b+1) (2*(c+1)))

lemma embed_C {Q : Collision.Poly K} (hQ : Ker L D a b c Q) :
    Ker L D a b (c+1) (X 1 * X 3 * Q) := by
  obtain ⟨sup,⟨sym,alt⟩,contact⟩ := hQ
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro t ht
    simp only [X,monomial_mul,one_mul] at ht
    obtain ⟨w,hw,rfl⟩ := shift_back ht
    have h := sup w hw
    simp [allowed] at h ⊢
    omega
  · rw [map_mul,sym,map_mul]
    simp [swapSlots,mul_comm]
  · rw [map_mul,alt,mul_zero]
  intro e f meets
  have z := contact e f meets
  unfold value at *
  rw [map_mul,z,mul_zero]

theorem up_C {Q : Collision.Poly K} (h : Ker L D a b c Q) :
    Ker L D a b (c+1) (δC K * Q) := by
  refine ⟨(support_δC a b c Q).mpr h.1,⟨?_,?_⟩,?_⟩
  · rw [map_mul,sym_C,h.2.1.1]
  · rw [map_mul,h.2.1.2,mul_zero]
  intro e d eq
  have z := h.2.2 e d eq
  unfold value at *
  rw [map_mul,z,mul_zero]

variable [CharP K 2]
    (inj : Function.Injective (fun ij : Fin (2*a+1) × Fin (2*b+1) => L.s ij.1 / L.t ij.2))

include inj in
lemma contact_C {Q : Collision.Poly K} (sup : Support a b c Q)
    (sym : swapSlots Q = Q) (h : Contact L D (δC K * Q)) : Contact L D Q := by
  have diag := edge_diagonal L D sup h
  intro e d meet
  by_contra ne
  obtain ⟨k,x,y,rfl,rfl⟩ := off_star L D inj h diag ne meet
  apply ne
  refine form_star_moment L D k Q sup sym diag ?_ x y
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

include inj in
theorem down_C [Infinite K] (Q : Collision.Poly K) (h : Ker L D a b (c+1) (δC K * Q)) :
    Ker L D a b c Q := by
  have sup := (support_δC a b c Q).mp h.1
  have sym := h.2.1.1
  rw [map_mul,sym_C] at sym
  have s := mul_left_cancel₀ nz_C sym
  exact ⟨sup,alternating_of_edges L sup s (edge_diagonal L D sup h.2.2),
    contact_C L D inj sup s h.2.2⟩

theorem strip_C [Infinite K]
    (inj : Function.Injective (fun ij : Fin (2*a+1) × Fin (2*b+1) => L.s ij.1 / L.t ij.2))
    (J : Collision.Poly K) :
    Ker L D a b (c+1) J ∧ Vanishes (δC K) J ↔
    ∃ Q, Ker L D a b c Q ∧ J = δC K * Q := by
  constructor
  · rintro ⟨ker,h⟩
    obtain ⟨Q,rfl⟩ := δC_dvd h
    exact ⟨Q,down_C L D inj Q ker,rfl⟩
  rintro ⟨Q,h,rfl⟩
  refine ⟨up_C L D h,?_⟩
  intro p q z
  unfold value at *
  rw [map_mul,z,zero_mul]

include inj
variable [Infinite K]

theorem zero_C
    (div : ∀ J, Ker L D a b (c+1) J → δC K ∣ J) :
    ∀ J, Ker L D a b (c+1) J → J = 0 := by
  apply degree_descent 0 (δC K) (X 1 * X 3) _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    _ (fun Q h => embed_C L D (down_C L D inj Q h)) div
  rw [degree_C,degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_of_ne (by decide)]
  decide

theorem criterion :
    (∀ J, Ker L D a b (c+1) J → J = 0) ↔
    ∀ J, Ker L D a b (c+1) J → ∀ u v w, value J (u,w*u) (v,w*v) = 0 := by
  constructor
  · intro h J k u v w
    rw [h J k]
    simp [value]
  exact fun lines => zero_C L D inj fun J k => δC_dvd_of_lines (lines J k)

theorem strip_zero (strip : ∀ J, Ker L D a b (c+1) J → Vanishes (δC K) J) :
    ∀ J, Ker L D a b (c+1) J → J = 0 :=
  zero_C L D inj fun J h => δC_dvd (strip J h)

#print axioms strip_C
#print axioms criterion
#print axioms strip_zero
end
end Harborth.BasePaper.Pencil.Strip.Radial
