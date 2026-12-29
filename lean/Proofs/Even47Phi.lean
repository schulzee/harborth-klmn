import Even47Moment
import BalancedDetector

namespace Harborth.Even47
open Harborth.Paper1 Harborth.Paper2 Finset
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {k : ℕ}
abbrev BoxIndex (k : ℕ) := Fin (k-1+1) × Fin (k-2+1)

def phi (w : A k → K) (D : A k → A k → K) :
    Matrix (BoxIndex k) (BoxIndex k) K :=
  Matrix.of fun i j => ∑ p, ∑ q,
    D p q * weight w p * weight w q * (w p + w q) *
    w p ^ (j.1.val + i.2.val) * w q ^ (j.2.val + i.1.val)

omit [CharP K 2] in
theorem phi_add (w : A k → K) (D G : A k → A k → K) :
    phi w (D+G) = phi w D + phi w G := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul, sum_add_distrib]

omit [CharP K 2] in
theorem phi_swap (w : A k → K) (D : A k → A k → K) :
    phi w (fun p q => D q p) = (phi w D)ᵀ := by
  ext i j
  simp only [phi, Matrix.of_apply, Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

theorem phi_tournament [Algebra F K] (hk : 2 ≤ k) {w : A k → K}
    (hw : AlgebraicIndependent F w) (L : Tournament (A k)) :
    (phi w (fun p q => tourEntry (K := K) (L.adj p q))).det ≠ 0 := by
  have e : phi w (fun p q => tourEntry (K := K) (L.adj p q)) =
      (biformMat L w (k-1) (k-2))ᵀ := by
    ext i j
    simp only [phi, Matrix.of_apply, Matrix.transpose_apply, biformMat, weight_eq,
      lagWt_eq_lagrangeWeight, CharTwo.sub_eq_add]
  rw [e, Matrix.det_transpose]
  let φ : MvPolynomial (A k) F →+* K := (MvPolynomial.aeval w).toRingHom
  have hφ : Function.Injective φ := hw
  let ψ : GenField (2*k) F →+* K := IsFractionRing.lift hφ
  have node : ψ ∘ genNodes (2*k) F = w := by
    funext i
    unfold ψ genNodes
    rw [Function.comp_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X w i
  have det := balanced_detector (a := k-1) (b := k-2) (by omega) (by omega) (by omega) L
  rw [← node]
  exact extend_detector ψ L _ det.1

#print axioms phi_tournament
end
end Harborth.Even47
