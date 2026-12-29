import SixColumnHalf
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n a : ℕ} {W : Nodes K n} {J Q H V C P : Grid n K}

lemma restricted (reg : Regular W) (hv : Vert V) (ep : P=H+V) {m : ℕ} (r : Rows W J m)
    (p q k l : ℕ) (hk : k+1 < m) : test W P J p q k l = test W H J p q k l ∧
    (test W P (raise W (shift W J)) p q k l =
      step (test W H J) (p+1) q k l + step (test W H J) p (q+1) k l) := by
  have e (p q k l : ℕ) (h : k < m) : test W P J p q k l = test W H J p q k l := by
    rw [ep,test_add,vertical_zero reg hv r p q k l h,add_zero]
  refine ⟨e p q k l (by omega),?_⟩
  rw [test_linear,test_shift,test_shift]
  simp only [step,fun p q l => e p q (k+1) l hk,fun p q l => e p q k l (by omega)]

variable [CharP K 2]

theorem six_column (hn : n=2*a+1) (ha : 4 ≤ a) (reg : Regular W) (ind : independent W)
    (bc : Binary C) (tour : ∀ i, Tour (slice C i i))
    (bp : Binary P) (hh : Hor H) (hv : Vert V) (ep : P=H+V)
    (sp : Split W C P) (rem : Remainder C H)
    (hq : Span W (Half a) Q) (half : J = Q+flip Q)
    (cross : Cross C J) (key : Key a W P J) : J = 0 := by
  have h : Span W (Support a) J := by rw [half]; exact hq.full
  have prod := h.product (hq.weaken fun _ _ _ _ ok => ok.1)
  have s : Sym J := by
    rw [half]
    intro r t i j; simp [flip,add_comm]
  have d (r i) : J r r i i = 0 := by rw [half]; simp [flip,CharTwo.add_self_eq_zero]
  have square := (square_lhs hn tour prod s d cross half).symm.trans
    (square_rhs hn sp prod s half (half_zero key hq))
  have r := h.rows hn reg
  apply base (laws hn reg ind tour hh rem) (by omega) (h.cols reg) r s cross d (h.top hn reg)
  · intro p q k l hp hq hk hl
    rw [reg.1,master ind bc bp square p q k l hp hq (by omega) (by omega),ep,test_add,test_add,
      vertical_zero reg hv r p q k l hk,vertical_zero reg hv r p q l k hl,add_zero,add_zero]
  · intro p q k l hp hq hk hl
    rw [← (restricted reg hv ep r p q k l (by omega)).2]
    exact key (q-2) p q k l (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro diag p q k l hp hq hk hl
    rw [← (restricted reg hv ep (r.improve diag (h.top hn reg)) p q k l (by omega)).2]
    exact key (q-2) p q k l (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms six_column
end
end Harborth.SixColumn
