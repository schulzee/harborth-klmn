import TwoEven47InjectDivide
import TwoEven47InjectSquare
import TwoEven47MaskRule
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}

theorem positive_of (_ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J) (h : DoneX G S J) :
    PositiveX G S :=
  positive hb H.toRegular h (square (fun hf hx => mask_rule G hf hx) H h.1)

theorem division (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (dx : DoneX G S J) (dy : xi ∣ J ∧ PositiveY G S) :
    ∃ T' J', J = wz * J' ∧ Next G T' J' := by
  obtain ⟨g,e⟩ := double_dvd dy.1 dx.1
  refine ⟨divided S,g,e,divided_strong ha hb H dy.1 dx.1
    (positive_of ha hb H dx) dy.2,divided_deep ha hb H dy.1 dx.1 e,?_,?_⟩
  · apply mul_left_cancel₀ wz_ne
    rw [← rev_prod,← e,H.sym]
  · intro i p q r ne nq cross
    have h := H.vanJ i p q r ne nq cross
    rw [e,map_mul,tab_wz] at h
    change (s p + s r) * (u i + u q) * tab g i p q r = 0 at h
    apply (mul_eq_zero.mp h).resolve_left
    exact mul_ne_zero (fun t => ne (Harborth.Even47.Ordered.s_injective (CharTwo.add_eq_zero.mp t)))
      (fun t => nq (Harborth.Even47.Ordered.u_injective (CharTwo.add_eq_zero.mp t)))

#print axioms positive_of
#print axioms division
end
end Harborth.TwoEven47.Inject
