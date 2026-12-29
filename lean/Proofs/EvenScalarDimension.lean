import EvenScalarShift
namespace Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

theorem diagonal_identity {J : Coeff K} {p : ℕ} (alt : Alternating a J p)
    (g : ℕ) (x : K) :
    (∑ i : Fin (a+2) × Fin (a+2),
      (A J p g i.1 i.2 + corr J p g i.1 i.2) * x^(i.1.val+i.2.val)) = 0 := by
  have z : (∑ e : Fin (a+2), ∑ h : Fin (a+2),
        corr J p g e h * (x^e.val * x^h.val)) = diag a J p g x := by
    symm
    refine (alt g x).trans ?_
    unfold corr
    split
    · rfl
    split
    · rfl
    simp
  simp only [Fintype.sum_prod_type,add_mul,pow_add,Finset.sum_add_distrib,z]
  exact CharTwo.add_self_eq_zero _

namespace Grid
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable [Infinite K]

theorem delta_moment (ha : 3 ≤ a) (hd : 3 ≤ d) {J : Coeff K}
    (s : Supported a d J) (alt : Alternating a J (d-2))
    {U : Tri K} (ext : G.Extended φ U) :
    G.H φ (fun x v y => y * (U x v y * Δ a d J (d-2) x v y)) = 0 := by
  unfold Δ
  simp only [Finset.mul_sum,mul_add]
  rw [H_sum]
  apply Finset.sum_eq_zero
  intro g _
  let f (n : ℕ) := G.mom φ U g (n+1-(a+2)) (min (n+1) (a+2))
  have z := moments_of_identity
    (fun i : Fin (a+2) × Fin (a+2) => A J (d-2) g i.1 i.2 + corr J (d-2) g i.1 i.2)
    (fun i => i.1.val+i.2.val) (diagonal_identity alt g) f
  rw [Fintype.sum_prod_type] at z
  refine Eq.trans ?_ z
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [H_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [H_add_tri,mom_term,mom_term,add_mul]
  congr 1
  · by_cases t : A J (d-2) g e h = 0
    · rw [t,zero_mul,zero_mul]
    have l := A_low s hd t
    rw [G.move φ ext g (by omega) _ _ (by omega) (by omega)]
    simp only [f,Nat.add_assoc]
  · by_cases t : corr J (d-2) g e h = 0
    · rw [t,zero_mul,zero_mul]
    have l := corr_low s hd t
    rw [G.move φ ext g (by omega) _ _ (by omega) (by omega)]
    have eq : min e.val (a-3) + (h.val + (e.val-(a-3))+1) = e.val+h.val+1 := by omega
    rw [eq]

theorem X_of_extract (ha : 3 ≤ a) (hd : 3 ≤ d) {J : Coeff K}
    (s : Supported a d J) (alt : Alternating a J (d-2)) (z : extract a d J = 0)
    (ext : G.Extended φ (part a d J (d+1))) : G.X φ J = 0 := by
  unfold X scalar
  rw [delta_high_zero s ha hd z]
  simp only [Pi.zero_apply,mul_zero,add_zero]
  exact G.delta_moment φ ha hd s alt ext

/-- Relative to #204 Theorem 1 and the square extension of (E), the map
to the three indicated coefficient polynomials is injective. -/
structure Reduction (W : Submodule K (Coeff K)) : Prop where
  support : ∀ J ∈ W, Supported a d J
  alt : ∀ J ∈ W, Alternating a J (d-2)
  extend : ∀ J ∈ W, extract a d J = 0 → G.Extended φ (part a d J (d+1))
  detect : ∀ J ∈ W, G.X φ J = 0 → J = 0

theorem injective (ha : 3 ≤ a) (hd : 3 ≤ d) {W : Submodule K (Coeff K)}
    (r : G.Reduction φ W) : Function.Injective ((extract a d).comp W.subtype) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro J h
  apply Subtype.ext
  exact r.detect J J.property (G.X_of_extract φ ha hd (r.support J J.property)
    (r.alt J J.property) h (r.extend J J.property h))

theorem bound (ha : 3 ≤ a) (hd : 3 ≤ d) {W : Submodule K (Coeff K)}
    (r : G.Reduction φ W) : Module.finrank K W ≤ b a d := by
  simpa only [Module.finrank_pi,size] using LinearMap.finrank_le_finrank_of_injective
    (G.injective φ ha hd r)

theorem both (ha : 3 ≤ a) (hd : 3 ≤ d) {W V : Submodule K (Coeff K)}
    (r : G.Reduction φ W) (T : Grid K (2*d) (2*a)) (ψ : Mask K (2*d) (2*a))
    (t : T.Reduction ψ V) {n : ℕ} (c : n ≤ Module.finrank K W)
    (c' : n ≤ Module.finrank K V) : n ≤ min (b a d) (b d a) :=
  le_min (c.trans (G.bound φ ha hd r)) (c'.trans (T.bound ψ hd ha t))

#print axioms delta_moment
#print axioms X_of_extract
#print axioms both
end Grid
end
end Harborth.EvenScalar
