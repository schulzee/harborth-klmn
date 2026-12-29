import TwoEven47GridMoments
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev High (a : ℕ) := Fin a × Fin (a+1)

theorem interpolate {Z : Type} [Field Z] {v : A a → Z} (hv : Function.Injective v)
    (nz : ∀ i, v i ≠ 0) (ha : 0 < a) (b : ℕ) (f : A a → Z) :
    ∃ c : High a → Z, ∀ p,
      f p = ∑ i, c i * (v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)) := by
  let M : Matrix (A a) (High a) Z :=
    Matrix.of fun p i => v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)
  have inj : Function.Injective Mᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    have h := vanish_rect hv nz (m:=a) (l:=a+1) ha (by omega) (by omega)
      (fun i => (v i)⁻¹ ^ b * d i) (by
        intro i j
        have z := congrFun hd (i,j)
        simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,M,of_apply,pow_add,
          Pi.zero_apply] at z
        rw [← z]
        apply sum_congr rfl;intro p _
        ring)
    exact funext fun p => (mul_eq_zero.mp (show (v p)⁻¹ ^ b * d p = 0 from congrFun h p)).resolve_left
      (pow_ne_zero _ (inv_ne_zero (nz p)))
  have full : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full f
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  exact sum_congr rfl fun i _ => mul_comm _ _


#print axioms interpolate
end
end Harborth.TwoEven47.Special
