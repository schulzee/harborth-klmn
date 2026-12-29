import StripDefs

/-! Card 120, Lemma 1(iii). The slopes of the grid points are pairwise
distinct for the generic nodes and avoid every spoke slope. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper MvPolynomial
noncomputable section
variable {K : Type} [Field K] {l m n : ℕ}

theorem generic_slope (l m n : ℕ) :
    Function.Injective (fun ij : Fin l × Fin m =>
      (generic l m n).s ij.1 / (generic l m n).t ij.2) := by
  rintro ⟨i,j⟩ ⟨p,q⟩ h
  have eq := (div_eq_div_iff ((generic l m n).nt j) ((generic l m n).nt q)).mp h
  have ep : (X (.inl i) : Ring3 l m n) * X (.inr (.inl q)) =
      X (.inl p) * X (.inr (.inl j)) := by
    apply IsFractionRing.injective (Ring3 l m n) (Field3 l m n)
    rw [map_mul,map_mul]
    exact eq
  have same : i = p := by
    by_contra ne
    have := congrArg (eval fun v : V l m n => if v = .inl i then (0 : ZMod 2) else 1) ep
    simp [Ne.symm ne] at this
  subst p
  exact Prod.ext rfl ((generic l m n).ht (mul_left_cancel₀ ((generic l m n).ns i) eq).symm)

variable (L : Nodes K l m n)

private lemma classifyC (e : Edge l m n) :
    (∃ ij : Fin l × Fin m, e = .inl ij) ∨ (∃ k i, e = starC k i) := by
  rcases e with ij | (⟨j,k⟩|⟨k,i⟩)
  · exact Or.inl ⟨ij,rfl⟩
  · exact Or.inr ⟨k,.inr j,rfl⟩
  · exact Or.inr ⟨k,.inl i,rfl⟩

private lemma slope_star (k : Fin n) (i : Fin l ⊕ Fin m) :
    (point L (starC k i)).2 / (point L (starC k i)).1 = L.w k := by
  cases i with
  | inl i =>
    exact (div_eq_iff (div_ne_zero (L.ns i) (L.nw k))).mpr (mul_div_cancel₀ _ (L.nw k)).symm
  | inr j => exact mul_div_cancel_right₀ _ (L.nt j)

private lemma point_x_ne (e : Edge l m n) : (point L e).1 ≠ 0 := by
  rcases e with ⟨i,j⟩ | (⟨j,k⟩|⟨k,i⟩)
  · exact L.nt j
  · exact L.nt j
  · exact div_ne_zero (L.ns i) (L.nw k)

theorem star_of_deltaC [CharP K 2]
    (inj : Function.Injective (fun ij : Fin l × Fin m => L.s ij.1 / L.t ij.2))
    {e d : Edge l m n} (ne : e ≠ d) (h : value (δC K) (point L e) (point L d) = 0) :
    ∃ k i j, e = starC k i ∧ d = starC k j := by
  have eq : (point L e).2 / (point L e).1 = (point L d).2 / (point L d).1 := by
    apply (div_eq_div_iff (point_x_ne L e) (point_x_ne L d)).mpr
    simp [value,δC,← CharTwo.sub_eq_add,sub_eq_zero] at h
    exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))
  rcases classifyC e with ⟨ij,rfl⟩|⟨k,i,rfl⟩ <;>
    rcases classifyC d with ⟨pq,rfl⟩|⟨f,j,rfl⟩
  · exact (ne (congrArg Sum.inl (inj eq))).elim
  · rw [slope_star] at eq
    exact (L.triple ij.1 ij.2 f ((div_eq_iff (L.nt ij.2)).mp eq)).elim
  · rw [slope_star] at eq
    exact (L.triple pq.1 pq.2 k ((div_eq_iff (L.nt pq.2)).mp eq.symm)).elim
  · rw [slope_star,slope_star] at eq
    obtain rfl := L.hw eq
    exact ⟨_,_,_,rfl,rfl⟩

#print axioms generic_slope
#print axioms star_of_deltaC
end
end Harborth.BasePaper.Pencil.Strip
