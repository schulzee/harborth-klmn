import Even47Variance
import Even47Field

namespace Harborth.Even47
open Finset Harborth.MainConjecture
noncomputable section
variable {a d : ℕ}

def pad (x : A a × A d → F) : E a d → F := Sum.elim x (fun _ => 0)

theorem pad_cycle (x : A a × A d → F) (r : ∀ p, ∑ i, x (p,i) = 0)
    (c : ∀ i, ∑ p, x (p,i) = 0) : boundary (pad x) = 0 := by
  funext v
  rcases v with _ | (p|i)
  · simp [boundary,Fintype.sum_sum_type,pad,ends]
  · simp [boundary,Fintype.sum_sum_type,pad,ends,Fintype.sum_prod_type]
    rw [sum_comm]
    simpa using r p
  · simp [boundary,Fintype.sum_sum_type,pad,ends,Fintype.sum_prod_type,c]

def restrictGrid (D : B1 a d) : BipTable a (A d) where
  R e f := D.R (.inl e) (.inl f)
  incident i p q h := D.incident _ _ (by simp [h]) (by simp [ends])
  separate i j p q h g := D.separate _ _ (by simp [ends,Ne.symm h,Ne.symm g])
  cycles x y xr xc yr yc := by
    simpa [Fintype.sum_sum_type,pad] using D.cycles _ _ (pad_cycle x xr xc) (pad_cycle y yr yc)

theorem count_grid (D : B1 a d) : (restrictGrid D).count = gridCount D := by
  simp only [BipTable.count,BipTable.oneWay,gridCount,card_filter,Nat.cast_sum,
    Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => arg 2; ext p; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h,restrictGrid]
  simp only [card_filter,Nat.cast_sum]
  rfl

theorem excess_nonneg (D : B1 a d) (ha : 2 ≤ a) (hd : 2 ≤ d) : 0 ≤ excess D := by
  have hx : AlgebraicIndependent F (s (a:=a) (d:=d)) :=
    (independent_nodes a d).comp (fun p => .inl (.inl p)) (by intro p q h; simpa using h)
  have hy : Function.Injective (u (a:=a) (d:=d)) :=
    (independent_nodes a d).injective.comp (show Function.Injective
      (fun q : A d => (Sum.inl (Sum.inr q) : T a d ⊕ T a d)) by intro p q h; simpa using h)
  let : Nonempty (A a) := ⟨⟨0,by omega⟩⟩
  let : Infinite (K a d) := Infinite.of_injective (MvPolynomial.aeval (R:=F) (s (a:=a) (d:=d))) hx
  have t := (restrictGrid D).estimate s u ha hx hy ⟨0,by omega⟩
  have h := t.1.trans t.2
  rw [count_grid,Fintype.card_fin] at h
  have e (n : ℕ) : (z (2*n) : ℤ) = (n:ℤ)*(n-1) := by
    have he := Parity.z_fourfold (2*n)
    rw [Parity.eps_two] at he
    push_cast at he
    linarith
  rw [e,e] at h
  unfold excess
  linarith

#print axioms excess_nonneg
end
end Harborth.Even47
