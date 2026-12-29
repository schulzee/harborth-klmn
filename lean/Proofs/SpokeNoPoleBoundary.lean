import SpokeCoupledTarget
import SpokeNoPoleSample

namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Finset Pencil Coupled
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d h : ℕ}
  (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
  (A : MatrixU K a d h) (U : Tensor K a d)

theorem boundary (hd : 0 < d) (nz : ∀ r, G.w r ≠ 0) (terminal : Terminal G D A 0)
    (eval : ∀ r x Y : K, r ≠ 0 → x ≠ 0 → x+Y ≠ 0 →
      ev _ r Y (sample U r x) = ∑ p, ∑ q, if p.k=h then A p q * r^p.j * gg q x Y else 0)
    (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) (α γ : Fin a) :
    ∑ j : Cell a d, ∑ i : Cell a d,
      fill i₀ j₀ (fun r => (den G.w r)⁻¹ * G.w r ^ α.val *
        ev _ (G.w r) (G.s j.1) (sample U (G.w r) (G.t j.2))) i *
      G.base j.1 j.2 * G.s j.1 ^ γ.val * D.matrix K (.inl i) (.inl j) = 0 := by
  have col (j : Cell a d) :
      (fun r => (den G.w r)⁻¹ * G.w r ^ α.val *
        ev _ (G.w r) (G.s j.1) (sample U (G.w r) (G.t j.2))) =
        ∑ p, ∑ q, (if p.k=h then A p q * gg q (G.t j.2) (G.s j.1) else 0) •
          G.spoke α.val p.j := by
    funext r
    rw [eval _ (G.t j.2) _ (nz r) (nz (.inr j.2)) (sum_ne G j.1 j.2)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Grid.spoke]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    split <;> ring
  simp_rw [col,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine Eq.trans ?_ (terminal i₀ j₀ α.val 0 γ.val (by omega) (by omega) (by omega))
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases e : p.k = h
  · simp only [Nat.add_zero,if_pos e,mul_sum,coupled,pow_zero,one_mul,div_one]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · simp [e]

#print axioms boundary
end
end Harborth.BasePaper.Spoke.NoPole
