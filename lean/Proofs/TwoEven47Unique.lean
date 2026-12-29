import TwoEven47Special
import TwoEven47Dual
namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Module Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

abbrev Vec (k n t : ℕ) (Z : Type) [Field Z] := Coord k n t → Z[X]

theorem rigid {Z : Type} [Field Z] {l : A k → Z}
    (hl : Function.Injective l) {f g : Z[X]}
    (hf : f.degree < ↑(k-1)) (hg : g.degree < ↑(k-1))
    (h : ∀ i, f.eval (l i) = l i ^ (k-1) * g.eval (l i)) : g = 0 := by
  by_contra q
  have q' := (natDegree_lt_iff_degree_lt q).mpr hg
  have h' : f = X^(k-1) * g := by
    apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
    · rw [card_univ,Fintype.card_fin]
      exact lt_of_lt_of_le hf (by norm_cast; omega)
    · rw [card_univ,Fintype.card_fin]
      apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) q)).mp
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q,natDegree_X_pow]
      omega
    intro i _
    simpa using h i
  rw [h'] at hf
  have p := (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) q)).mpr hf
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q,natDegree_X_pow] at p
  omega

theorem uniqueQ (hk : 2 ≤ k) (hl : Function.Injective l)
    {v : Vec k n t Z} (hv : v ∈ Qspace B l y b l t)
    (hz : ∀ i, v (.inl i) = 0) : v = 0 := by
  let z : Fin k := ⟨0,by omega⟩
  let m : Fin k := ⟨k-1,by omega⟩
  obtain ⟨hw,hu⟩ := mem_space.mp hv
  have h (i : Right k n t) (r : A k) :
      (v (.inr i)).eval (l r) = l r ^ i.1.val * (v (.inr (z,i.2))).eval (l r) := by
    simpa only [diff,ev_apply,hz,eval_zero,mul_zero,sum_const_zero,zero_add] using
      (mem_Q B l y b r _).mp (hu r) i
  have d (u : Fin (n-t)) : v (.inr (z,u)) = 0 :=
    rigid hl (mem_box.mp hw (.inr (m,u))) (mem_box.mp hw _) (h (m,u))
  funext i
  cases i with
  | inl i => exact hz i
  | inr i =>
    apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
    · rw [card_univ,Fintype.card_fin]
      exact lt_of_lt_of_le (mem_box.mp hw _) (by norm_cast; omega)
    · rw [Pi.zero_apply,degree_zero]; exact WithBot.bot_lt_coe _
    intro r _
    rw [h i,d]
    simp

#print axioms uniqueQ
end
end Harborth.TwoEven47.TraceSystem
