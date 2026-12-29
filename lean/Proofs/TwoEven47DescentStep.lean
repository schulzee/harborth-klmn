import TwoEven47InjectFinal
import TwoEven47DescentReady

/-! R95 §11. Each division reduces total degree and restores the two initial systems. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

theorem prepared_zero_of
    (first : ∀ {a b : ℕ} {G : B1 a b} {T : Tail a b} {J : Poly a b},
      2 ≤ a → 2 ≤ b → Ready G T J → DoneX G T J)
    (ha : 2 ≤ a) (hb : 2 ≤ b) {G : B1 a b} {J : Poly a b} (h : Prepared G J) : J = 0 := by
  induction J using WellFounded.induction (measure (fun J : Poly a b => J.totalDegree)).wf with
  | h J ih =>
    obtain ⟨T,T',A,B,e⟩ := h
    have dx := first ha hb A
    have dy := first hb ha B
    have py := exchange (positive_of hb ha B.toCore dy)
    have p : PositiveY G T := by
      intro i x y s t k
      rw [e i k.2.2.2.2.2.2]
      exact py _ _ _ _ _ k
    obtain ⟨S,F,rfl,H⟩ := division ha hb A.toCore dx ⟨swap_dvd dy.1,p⟩
    by_cases z : F = 0
    · rw [z,mul_zero]
    have small : F.totalDegree < (wz*F).totalDegree := by
      rw [totalDegree_mul_of_isDomain wz_ne z]
      exact Nat.lt_add_of_pos_left wz_degree
    exact (congrArg (wz * ·) (ih F small (H.prepared ha hb))).trans (mul_zero _)

#print axioms prepared_zero_of
end
end Harborth.TwoEven47.Inject
