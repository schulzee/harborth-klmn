import Even47LastDivision
namespace Harborth.Even47.Compare
open Finset Harborth.Paper1
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [Algebra F k] {a d : ℕ}

theorem end_rows (D : B1 a d) (hd : 2 ≤ d) {s : A a → k} (hs : Function.Injective s)
    {u : A d → k} (hu : AlgebraicIndependent F u)
    (B : ℕ → Rows k a d) (L : ℕ)
    (deg : ∀ r, ∃ f : Fin d → Fin d → k, ∀ b t,
      B L r b t = ∑ i, ∑ j, u b ^ i.val * u t ^ j.val * f i j)
    (diag : ∀ m ≤ L, ∀ r b, B m r b b = 0)
    (div : quotients u B (L+1))
    (hz : ∀ p < d, ∀ q < d, ∀ n < 2*a, Z D s u B n L p q = 0) :
    ∀ m ≤ L, ∀ r b t, B m r b t = 0 := by
  have fac : ∀ r, ∃ Q : BivPoly k (d-1) (d-2), ∀ b t,
      B L r b t = (u b + u t) * evalBiv Q (u b) (u t) := by
    intro r
    obtain ⟨f,hf⟩ := deg r
    obtain ⟨Q,hQ⟩ := last_factor hd hu.injective f (fun b =>
      (hf b b).symm.trans (diag L le_rfl r b))
    exact ⟨Q,fun b t => (hf b t).trans (hQ _ _)⟩
  choose Q hQ using fac
  have z := last D hd hs hu B L Q hQ hz
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    intro r b t
    rw [hQ,z]
    simp [evalBiv]
  | of_succ m hm ih =>
    intro r b t
    by_cases e : t = b
    · subst t; exact diag m hm.le r b
    rw [← div m (by omega) r b t e,ih,mul_zero]

#print axioms end_rows
end
end Harborth.Even47.Compare
