import FamilyMoments

namespace Harborth.Family.Cubic
open Polynomial Harborth.Paper1
variable {K V W L : Type} [Field K] [Fintype V] [Field L]
    [Algebra (MvPolynomial (Fin 11) K) L] [IsFractionRing (MvPolynomial (Fin 11) K) L]

noncomputable def nodes (K L : Type) [Field K] [Field L]
    [Algebra (MvPolynomial (Fin 11) K) L] (i : Fin 11) : L :=
  algebraMap (MvPolynomial (Fin 11) K) L (MvPolynomial.X i)

def Moments9 (A : Fin 11 → W → V → K) (p : V → L[X]) : Prop :=
  let x := nodes K L
  ∀ t (k : ℕ), k ≤ 8 →
    ∑ i, (lagrangeWeight x i)^2 * x i^k *
      (∑ j, algebraMap (MvPolynomial (Fin 11) K) L (MvPolynomial.C (A i t j)) *
        (p j).eval (x i)) = 0

/-- §6, division on the remaining rows. The nine powers suffice for
    *every* step after the first division. This uses the coefficient
    argument over the column field extended by the center labels. -/
theorem traceZero (A : Fin 11 → W → V → K)
    (inj : ∀ i (v : V → K), (∀ t, ∑ j, A i t j * v j = 0) → ∀ j, v j = 0)
    (p : V → L[X]) (degree : ∀ j, (p j).natDegree ≤ 7)
    (mom : Moments9 A p) : ∀ j, p j = 0 := by
  let f := algebraMap (MvPolynomial (Fin 11) K) L
  let x := nodes K L
  have hx : Function.Injective x :=
    (IsFractionRing.injective (MvPolynomial (Fin 11) K) L).comp MvPolynomial.X_injective
  let w := fun i j => lagrangeWeight x i * (p j).eval (x i)
  have low (k : ℕ) (hk : k ≤ 2) (j : V) : ∑ i, x i^k * w i j = 0 := by
    have step : (X^k * p j).natDegree ≤ 11 - 2 := natDegree_mul_le.trans
      (by rw [natDegree_X_pow]; have := degree j; omega)
    convert sum_lagrange_eq_zero hx (by decide) step using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [w]; ring
  let v := fun t i => ∑ j, f (MvPolynomial.C (A i t j)) * w i j
  have affine (t : W) : ∃ c d : L, ∀ i, v t i = c + x i * d := by
    apply Moments.affine hx _ 0 1 (by decide) (by decide)
    intro k hk
    convert mom t k hk using 1
    apply Finset.sum_congr rfl
    intro i _
    change lagrangeWeight x i * v t i * x i^k =
      lagrangeWeight x i^2 * x i^k * ∑ j, f (MvPolynomial.C (A i t j)) * (p j).eval (x i)
    unfold v w
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  choose c d cd using affine
  have vanish := (Nodes.rational 0 1 (by decide) A inj w c d
    (fun j => by simpa [x,nodes] using low 1 (by decide) j)
    (low 2 (by decide)) (fun i t => cd t i)).1
  intro j
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i
    have h : lagrangeWeight x i * (p j).eval (x i) = 0 := by
      change w i j = 0
      rw [vanish]; rfl
    exact (mul_eq_zero.mp h).resolve_left (lagrangeWeight_ne_zero hx i)
  · rw [Fintype.card_fin]; have := degree j; omega

#print axioms traceZero
end Harborth.Family.Cubic
