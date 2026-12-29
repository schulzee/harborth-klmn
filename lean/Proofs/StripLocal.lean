import StripTests
import StripSlope
import PencilProbe
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Harborth.Ribbon Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

variable [CharP K 2]
variable {Q : Collision.Poly K}
    (inj : Function.Injective (fun ij : Fin l × Fin m => L.s ij.1 / L.t ij.2))
    (h : Contact L D (δC K * Q)) (diag : ∀ e, value Q (point L e) (point L e) = 0)
include inj h diag

lemma off_star {e d} (q : value Q (point L e) (point L d) ≠ 0) (meet : Meets D e d) :
    ∃ k i j, e = starC k i ∧ d = starC k j := by
  apply star_of_deltaC L inj (fun eq => q (by rw [eq,diag]))
  have z := h e d meet
  unfold value at z
  rw [map_mul] at z
  exact (mul_eq_zero.mp z).resolve_right q

lemma local_sum
    (hQ : Support a b c Q) (k : Fin n) (i j : ℕ)
    {g f} (hg : Test L a b c g) (hf : Test L a b c f)
    (away : ∀ t, t ≠ k → ∀ p q, g (starC t p) * f (starC t q) = 0)
    (gp : ∀ p, g (starC k p) = (point L (starC k p)).1 ^ i)
    (fp : ∀ p, f (starC k p) = (point L (starC k p)).1 ^ j) :
    (∑ e, ∑ d, if ordered D (.inr (.inr k)) e d then
      μ L e * μ L d * value Q (point L e) (point L d) *
       (point L e).1 ^ i * (point L d).1 ^ j else 0) = 0 := by
  refine Eq.trans ?_ (contraction L D hQ hg hf)
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  by_cases q : value Q (point L e) (point L d) = 0
  · simp [q]
  by_cases meet : Meets D e d
  · obtain ⟨t,x,y,rfl,rfl⟩ := off_star L D inj h diag q meet
    by_cases ht : t = k
    · subst t
      have inc (p : Fin l ⊕ Fin m) : incident (.inr (.inr k)) (starC k p) := by
        cases p <;> simp [incident,starC,ends]
      have ne : starC k x ≠ starC k y := fun eq => q (by rw [eq,diag])
      rw [star_order D (inc x) (inc y) ne,gp,fp]
      simp [ordered,inc,mul_ite]
    · have notinc : ¬ incident (.inr (.inr k)) (starC t x) := by
        cases x <;> simp [incident,starC,ends,Ne.symm ht]
      rw [mul_assoc _ (g _) (f _),away t ht]
      simp [ordered,notinc]
  · have sep : Separate e d := by by_contra h'; exact meet (.inl h')
    have wt : D.wt e d = 0 := by by_contra h'; exact meet (.inr h')
    have no : ¬ordered D (.inr (.inr k)) e d := by
      rintro ⟨h₁,h₂,_⟩
      rcases h₁ with x|x <;> rcases h₂ with y|y <;>
        first | exact sep.1 (x.symm.trans y) | exact sep.2.1 (x.symm.trans y) |
          exact sep.2.2.1 (x.symm.trans y) | exact sep.2.2.2 (x.symm.trans y)
    rw [if_neg no,D.matrix_free sep,wt,Nat.cast_zero,mul_zero]

#print axioms local_sum
end
end Harborth.BasePaper.Pencil.Strip
