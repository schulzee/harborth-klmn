import TwoEven47DualReady
import TwoEven47GridDiagonal
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Strong.r_mem (h : Strong G T) (i : ℕ) :
    T.r i ∈ span a b (grade a b (i+1)) := by
  induction i using backwards T with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [T.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (span_mono ?_ (h.size i)) (shift_mem ih ?_)
    · intro x y s t k; unfold dim at k; exact ⟨0,by omega⟩
    · rintro x y s t ⟨d,k⟩; exact ⟨d+1,by omega⟩

def slim (a b : ℕ) : Pred := fun x y s t =>
  x+s+3 ≤ 2*a ∧ y+t+3 ≤ 2*b ∧ x+t+3 ≤ a+b ∧ y+s+3 ≤ a+b

theorem Next.rest (H : Next G T J) :
    J + T.r 0 ∈ span a b (fun _ _ s t => s+1<a ∧ t+1<b) := by
  have e : J + T.r 0 = center T J + rev (T.r 0) := by
    rw [center,add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [e]
  exact Submodule.add_mem _ (span_mono (by intros;omega) H.cen)
    (span_rev (H.toStrong.r_mem 0) (by rintro _ _ _ _ ⟨d,k⟩; omega))

theorem Next.bounds (H : Next G T J) : J ∈ span a b (slim a b) := by
  have e : J = center T J + (T.r 0 + rev (T.r 0)) := by
    rw [center,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [e]
  refine Submodule.add_mem _ (span_mono ?_ H.cen) (Submodule.add_mem _
    (span_mono ?_ (H.toStrong.r_mem 0)) (span_rev (H.toStrong.r_mem 0) ?_))
  · unfold slim; intros; omega
  all_goals rintro _ _ _ _ ⟨d,k⟩; unfold slim; omega

theorem Next.equation (H : Next G T J) :
    ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p * u q * (tab J q p q p)^2 =
    M G (wz * J^2) := by
  have hs : tab J ∈ Ordered.spanOf (Grid.support a b) := by
    have k := H.bounds
    clear H
    induction k using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,h,rfl⟩ := m
      rw [tab_mono]
      exact Ordered.mon_mem _ (by simp only [Grid.support]; unfold slim at h; omega)
    | zero => simp
    | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
    | smul c _ _ i => rw [map_smul];exact Submodule.smul_mem _ _ i
  have k := Grid.half_mask G hs
  rw [Grid.column hs H.vanJ] at k
  change _ = Positive.M G (tab (wz * J^2))
  rw [sq,← mul_assoc,map_mul tab,map_mul tab,tab_wz]
  have hr : tab J = Ordered.rev (tab J) := by rw [←tab_rev,H.sym]
  refine Eq.trans ?_ ((congrArg (Positive.M G) (congrArg (Ordered.wz a b * tab J * ·) hr)).symm)
  rw [Positive.via]
  refine Eq.trans ?_ k
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [mul_sum]
  apply sum_congr rfl; intro p _
  ring

#print axioms Next.equation
