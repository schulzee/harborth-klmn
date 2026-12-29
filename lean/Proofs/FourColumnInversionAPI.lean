import FourColumnInversionDefs
namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def gridVal (U : I a h → I a h → K) (x s v y : K) :=
  ∑ p, ∑ q, U p q * gg p x s * gg q v y

abbrev Coefs (K : Type) [Field K] (a : ℕ) :=
  Fin 4 → Fin (2*a+1) → Fin 4 → Fin (2*a+1) → K[X]

structure Reduced (U : I a h → I a h → K) (s : Fin (2*a+1) → K)
    (T u : Fin 4 → K) (φ : K →+* Fr K) (c : Fr K) (P : Coefs K a)
    (J : NoPole.Tensor K a 2) : Prop where
  ne : c ≠ 0
  rows : ∀ i, φ (s i) = cst K (s i)
  cols : ∀ i, φ (T i) = (δ K * cst K (u i))⁻¹
  vert : ∀ j r, D1 U (T j) (s r) = 0
  support : ∀ p q, U p q ≠ 0 → h ≤ p.k+1
  grid : ∀ r i t j,
    ∑ p : Fin 4, cst K (u i)^p.val * inc K (P p r j t) =
      c * cst K (u i)^2 * cst K (u j)^2 *
      (1+δ K*cst K (u i)*cst K (s r)) * (1+δ K*cst K (u j)*cst K (s t)) *
      φ (gridVal U (T i) (s r) (T j) (s t))
  pole : ∀ r j t, c * φ (D1 U (s r) (s t)) =
    δ K^2 * (δ K*cst K (s r))^2 *
    (∑ p : Fin 4, ((δ K*cst K (s r))⁻¹)^p.val * inc K (P p r j t)) /
    (1+δ K*cst K (u j)*cst K (s t))^3
  initial : ∀ r i t j, (∑ p : Fin 4, (u i)^p.val * (P p r j t).eval 0) =
    (u i+u j)*ev _ (s r) (s t) (NoPole.sample J (u i) (u j))

end
end Harborth.BasePaper.Spoke.Four
