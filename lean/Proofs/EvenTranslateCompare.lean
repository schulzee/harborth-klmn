import EvenTranslateDefs
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

open Module
/-- A nonzero witness of smaller coordinate support suffices for rank comparison. -/
lemma coordinate_rank {E τ : Type} [Field E] {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module E U] [Module K V] [Module.Finite E U] [Module.Finite K V]
    (f : τ → U →ₗ[E] E) (g : τ → V →ₗ[K] K)
    (h : ∀ u : U, u ≠ 0 → ∃ v : V, (∃ t, g t v ≠ 0) ∧ ∀ t, f t u = 0 → g t v = 0) :
    finrank E U ≤ finrank K V := by
  suffices ∀ n : ℕ, finrank K V ≤ n → finrank E U ≤ finrank K V from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing U V with
  | h n ih =>
    intro bd
    by_cases z : finrank E U = 0
    · omega
    have := finrank_pos_iff.mp (Nat.pos_of_ne_zero z)
    obtain ⟨u,hu⟩ := exists_ne (0 : U)
    obtain ⟨v,⟨t,ht⟩,_⟩ := h u hu
    have nz : 0 < finrank K (g t).range := by
      apply finrank_pos_iff.mpr
      exact ⟨⟨⟨g t v,v,rfl⟩,0,fun e => ht (congrArg Subtype.val e)⟩⟩
    have le := (f t).range.finrank_le
    rw [finrank_self] at le
    have gf := (g t).finrank_range_add_finrank_ker
    have ff := (f t).finrank_range_add_finrank_ker
    have hb := ih (finrank K (g t).ker) (by omega)
      (fun i => (f i).comp (f t).ker.subtype) (fun i => (g i).comp (g t).ker.subtype)
      (by
        intro w hw
        obtain ⟨y,hy,sub⟩ := h w.val (fun e => hw (Subtype.ext e))
        exact ⟨⟨y,sub t w.property⟩,hy,sub⟩) le_rfl
    omega
#print axioms coordinate_rank

end
end Harborth.EvenStage.OrderOne.Shift
