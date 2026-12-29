import PencilCycle

namespace Harborth.BasePaper.Pencil
variable {a b c : ℕ}
abbrev Rect (a b c : ℕ) := Fin (b+c+1) × Fin (a+c+1)
abbrev Low (a b c : ℕ) := {p : Rect a b c // p.1.val + p.2.val < c}
abbrev High (a b c : ℕ) := {p : Rect a b c // a+b+c < p.1.val + p.2.val}

/-- The low triangular corner has side c; index a point by
one plus its total degree and its first exponent. -/
def lowEquiv (a b c : ℕ) : Low a b c ≃ AltIndex (c+1) where
  toFun := fun ⟨⟨i,j⟩,h⟩ => ⟨⟨i.val+j.val+1, by dsimp at h; omega⟩,⟨i.val,by dsimp; omega⟩⟩
  invFun := fun ⟨u,v⟩ =>
    ⟨(⟨v.val,by omega⟩,⟨u.val-1-v.val,by omega⟩),by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    simp only at hv
    have eq : v + (u-1-v) + 1 = u := by omega
    dsimp
    exact Sigma.ext (Fin.ext eq) ((Fin.heq_ext_iff eq).mpr rfl)

def highEquiv (a b c : ℕ) : High a b c ≃ Low a b c where
  toFun := fun ⟨⟨i,j⟩,h⟩ => ⟨(i.rev,j.rev),by simp at h ⊢; omega⟩
  invFun := fun ⟨⟨i,j⟩,h⟩ => ⟨(i.rev,j.rev),by simp at h ⊢; omega⟩
  left_inv := by rintro ⟨⟨i,j⟩,h⟩; simp
  right_inv := by rintro ⟨⟨i,j⟩,h⟩; simp

def boxSplit (a b c : ℕ) : Rect a b c ≃ Mon a b c ⊕ Low a b c ⊕ High a b c where
  toFun p :=
    if lo : p.1.val + p.2.val < c then .inr (.inl ⟨p,lo⟩)
    else if hi : a+b+c < p.1.val + p.2.val then .inr (.inr ⟨p,hi⟩)
    else .inl ⟨p,by omega⟩
  invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  left_inv := by intro p; dsimp only; split <;> first | rfl | split <;> rfl
  right_inv := by
    rintro (⟨p,h⟩|⟨p,h⟩|⟨p,h⟩) <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
    · rw [dif_neg (by omega),dif_neg (by omega)]
    · rw [dif_pos h]
    · rw [dif_neg (by omega),dif_pos h]

theorem mon_card (a b c : ℕ) : Fintype.card (Mon a b c) = h a b c := by
  have E := Fintype.card_congr (boxSplit a b c)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_congr (highEquiv a b c), Fintype.card_congr (lowEquiv a b c), altCard] at E
  have z : (b+c+1)*(a+c+1) = h a b c + c*(c+1) := by unfold h; ring
  have := doubleChoose c
  omega

#print axioms mon_card
end Harborth.BasePaper.Pencil
