import StripDefs
import PencilInterpolation
import CollisionEquivMonomial

/-! Strip descent, T1.5. Identifying the two slots doubles all support
bounds. Edge interpolation still holds for this larger region, so no
square roots of the coefficients or symmetry are needed for vanishing. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ} {Q : Collision.Poly K}

private def diagCoeffs (Q : Collision.Poly K) (u : Mon (2*a) (2*b) (2*c)) :=
  ∑ d ∈ Q.support, if d 0 + d 2 = r u ∧ d 1 + d 3 = s u then coeff d Q else 0

private lemma expand_diag (hQ : Support a b c Q) :
    diagonal Q = ∑ u : Mon (2*a) (2*b) (2*c),
      C (diagCoeffs Q u) * (X 0 ^ r u * X 1 ^ s u) := by
  conv_lhs => rw [as_sum Q]
  simp only [diagCoeffs,map_sum,sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun d hd => ?_
  have hh := hQ d (mem_support_iff.mp hd)
  unfold allowed at hh
  let u : Mon (2*a) (2*b) (2*c) :=
    ⟨(⟨d 0+d 2,by omega⟩,⟨d 1+d 3,by omega⟩),by dsimp; omega⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [if_pos (show d 0 + d 2 = r u ∧ d 1 + d 3 = s u from ⟨rfl,rfl⟩)]
    rw [fold_monomial,monomial_eq,exp_prod]
    simp [foldExp,u,r,s]
  · intro v _ hv
    rw [if_neg (fun hh => hv (Subtype.ext (Prod.ext (Fin.ext hh.1.symm)
      (Fin.ext hh.2.symm)))), map_zero,zero_mul]

lemma value_diagonal (Q : Collision.Poly K) (p : K × K) :
    value Q p p = value (diagonal Q) p p := by
  unfold value
  rw [as_sum Q]
  simp only [map_sum,fold_monomial,eval_monomial,exp_prod,foldExp,quad0,quad1,quad2,quad3]
  refine sum_congr rfl fun d _ => ?_
  change coeff d Q * (p.1 ^ d 0 * (p.2 ^ d 1 * (p.1 ^ d 2 * p.2 ^ d 3))) =
    coeff d Q * (p.1 ^ (d 0 + d 2) * (p.2 ^ (d 1 + d 3) * (p.1 ^ 0 * p.2 ^ 0)))
  ring

variable [Infinite K]

theorem diagonal_of_edges (L : Nodes K l m n)
    (xcap : 2*b+2*c < m+n) (ycap : 2*a+2*c < l+n) (zcap : 2*a+2*b < l+m)
    (hQ : Support a b c Q) (hz : ∀ e, value Q (point L e) (point L e) = 0) :
    diagonal Q = 0 := by
  have zero : (diagCoeffs Q : Mon (2*a) (2*b) (2*c) → K) = 0 := by
    refine eval_zero L ?_ xcap ycap zcap
    funext e
    have he := hz e
    rw [value_diagonal,expand_diag hQ] at he
    simpa [value,evalEdge,ev] using he
  rw [expand_diag hQ,zero]
  simp

theorem alternating_of_edges (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (hQ : Support a b c Q) (symm : swapSlots Q = Q)
    (hz : ∀ e, value Q (point L e) (point L e) = 0) :
    Alternating Q :=
  ⟨symm,diagonal_of_edges L (by omega) (by omega) (by omega) hQ hz⟩

#print axioms diagonal_of_edges
#print axioms alternating_of_edges
end
end Harborth.BasePaper.Pencil.Strip
