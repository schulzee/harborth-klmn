import FamilyNodes

namespace Harborth.Family.Nodes
open MvPolynomial nonZeroDivisors
variable {K ι V W L : Type} [Field K] [Fintype ι] [Fintype V]
    [Field L] [Algebra (MvPolynomial ι K) L] [IsFractionRing (MvPolynomial ι K) L]

/-- §6, independent nodes lemma, in coordinates. Only two distinct indices
    and the positive moments are necessary in this argument. The nodes
    are the variables in the rational function field K(X_i | i ∈ ι).
    We use the coefficient inclusion C followed by the fraction map. -/
theorem rational (a b : ι) (ab : a ≠ b) (A : ι → W → V → K)
    (inj : ∀ i (v : V → K), (∀ t, ∑ j, A i t j * v j = 0) → ∀ j, v j = 0)
    (w : ι → V → L) (s₀ s₁ : W → L)
    (first : ∀ j, ∑ i, algebraMap (MvPolynomial ι K) L (X i) * w i j = 0)
    (second : ∀ j, ∑ i, (algebraMap (MvPolynomial ι K) L (X i))^2 * w i j = 0)
    (affine : ∀ i t, ∑ j, algebraMap (MvPolynomial ι K) L (C (A i t j)) * w i j =
      s₀ t + algebraMap (MvPolynomial ι K) L (X i) * s₁ t) :
    w = 0 ∧ s₀ = 0 ∧ s₁ = 0 := by
  classical
  let f := algebraMap (MvPolynomial ι K) L
  have fi : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (MvPolynomial ι K)⁰ (fun p : ι × V => w p.1 p.2)
  have clear (i : ι) (j : V) : ∃ p : MvPolynomial ι K, f p = f d * w i j := by
    obtain ⟨p,hp⟩ := hd (i,j)
    exact ⟨p,by simpa only [Algebra.smul_def] using hp⟩
  choose p ep using clear
  have scale (i t) : f (image A p i t) = f d * (s₀ t + f (X i) * s₁ t) := by
    rw [image,map_sum,← affine,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,ep]
    change f _ * (f d * w i j) = f d * (f _ * w i j)
    ring
  have z : p = 0 := by
    apply polynomial a b ab A inj
    · intro j
      apply fi
      rw [map_zero, map_sum]
      calc
        _ = f d * ∑ i, f (X i) * w i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul,ep]; ring
        _ = 0 := by rw [first, mul_zero]
    · intro j
      apply fi
      rw [map_zero,map_sum]
      calc
        _ = f d * (f (X a) * (∑ i, f (X i) * w i j) - ∑ i, (f (X i))^2 * w i j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul,map_mul,map_sub,ep]; ring
        _ = 0 := by rw [first,second]; ring
    · intro i t
      apply fi
      simp only [map_mul, map_sub, scale]
      ring
  have dn : f d ≠ 0 := fi.ne (nonZeroDivisors.ne_zero d.property) |>.trans_eq (map_zero f)
  have wz : w = 0 := by
    funext i j
    have h := ep i j
    rw [z,Pi.zero_apply,Pi.zero_apply,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left dn
  have vanish (i t) : s₀ t + f (X i) * s₁ t = 0 := by simpa [wz] using (affine i t).symm
  have sz : s₁ = 0 := by
    funext t
    have eq : (f (X a) - f (X b)) * s₁ t = 0 := by
      rw [sub_mul,sub_eq_zero]
      exact add_left_cancel ((vanish a t).trans (vanish b t).symm)
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (fi.ne (X_injective.ne ab)))
  exact ⟨wz,funext fun t => by simpa [sz] using vanish a t,sz⟩

#print axioms rational
end Harborth.Family.Nodes
