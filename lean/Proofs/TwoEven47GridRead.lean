import TwoEven47GridProjections
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.TwoEven47.Grid
def lp (i : Box a d j) : Powers := ⟨i.2.1.val,i.1.val,0,i.2.2.val⟩

theorem read_lead (v : Small a d j) (i : Box a d j) (hi : i.2.2.val ≤ a) :
    decode a d (lp i) (lead v) = v i := by
  classical
  have h := i.1.isLt
  have g := i.2.1.isLt
  change decode a d (lp i) (∑ k : Box a d j, if k.2.2.val ≤ a then v k • mono (lp k) else 0) = _
  rw [map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [if_pos hi,map_smul,decode_full _ _ (by simp only [lp]; omega),
      if_pos (show lp i = _ from rfl),smul_eq_mul,mul_one]
  intro k _ ne
  split
  · have e : lp i ≠ lp k := by
      intro eq
      simp only [lp,Powers.mk.injEq,Fin.val_inj] at eq
      exact ne (Prod.ext eq.2.1 (Prod.ext eq.1 eq.2.2.2)).symm
    rw [map_smul,decode_full _ _ (by simp only [lp];omega),if_neg e,smul_zero]
  rw [map_zero]

theorem read_Y (v : Small a d j) (i : Box a d j) (hi : a < i.2.2.val) :
    decode a d (yp i) (Y a d j v) = v i := by
  classical
  have := i.1.isLt
  rw [Y,LinearMap.sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [LinearMap.smulRight_apply,LinearMap.proj_apply,if_pos hi,map_smul,
      decode_full _ _ (by simp only [yp]; omega),if_pos rfl,smul_eq_mul,mul_one]
  intro k _ ne
  rw [LinearMap.smulRight_apply]
  split
  · have e : yp i ≠ yp k := by
      intro eq
      simp only [yp,Powers.mk.injEq,Fin.val_inj] at eq
      exact ne (Prod.ext eq.2.1 (Prod.ext eq.1 (Fin.ext (by omega)))).symm
    rw [map_smul,decode_full _ _ (by simp only [yp];omega),if_neg e,smul_zero]
  simp

theorem read_pair {D : B1 a d} {v : Small a d j} (h : v ∈ limA D j)
    (hx : X a d j v = 0) (hy : Y a d j v = 0) : v = 0 := by
  have z : P a d j v = 0 := by
    funext i p q r
    have e : u q ^ (d-1) * P a d j v i p q r = 0 := congrFun (congrFun (congrFun (congrFun hx i) p) q) r
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (u_ne q))
  have g := divided h
  rw [z,mul_zero] at g
  funext i
  rcases le_or_gt i.2.2.val a with l|l
  · rw [← read_lead v i l,← g,map_zero];rfl
  rw [← read_Y v i l,hy,map_zero];rfl

#print axioms read_pair
end
end Harborth.TwoEven47.Special
