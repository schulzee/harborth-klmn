import ThreeOdd47MaskSplit
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem at_mul (p q : Grid a b) (f g : Poly a b) :
    atPair p q (f*g) = atPair p q f * atPair p q g := by simp [atPair]

theorem diag_zero (hx : xi ∣ f) : fold diagK f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p = q
  · subst q
    simp [atPair,xi,CharTwo.add_self_eq_zero]
  simp [diagK,h]

theorem row_zero (hx : xi ∣ f) : fold (row G) f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [atPair,xi,h,CharTwo.add_self_eq_zero]
  simp [row,h]

theorem col_zero (hy : eta ∣ f) : fold (col G) f = 0 := by
  obtain ⟨g,rfl⟩ := hy
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.2 = q.2
  · simp [atPair,eta,h,CharTwo.add_self_eq_zero]
  simp [col,h]

theorem ordered_mul (hf : ordered G f = 0) (g : Poly a b) : ordered G (f*g) = 0 := by
  apply Prod.ext
  · funext z
    have h : atPair z.val.1 z.val.2 f = 0 := congrFun (congrArg Prod.fst hf) z
    exact (at_mul _ _ _ _).trans (by rw [h,zero_mul]; rfl)
  · funext z
    have h : atPair z.val.2 z.val.1 f = 0 := congrFun (congrArg Prod.snd hf) z
    exact (at_mul _ _ _ _).trans (by rw [h,zero_mul]; rfl)

theorem active_zero (hf : ordered G f = 0) : fold (active G) f = 0 := by
  rw [active_fold]
  refine sum_eq_zero fun z _ => ?_
  rw [show atPair z.val.1 z.val.2 f = 0 from congrFun (congrArg Prod.fst hf) z,mul_zero]

theorem R_col (hf : ordered G f = 0) (hx : xi ∣ f) : R G f = fold (col G) f := by
  rw [split_R,active_zero G hf,active_zero G (ordered_rev G _ hf),row_zero G hx,diag_zero hx]
  simp

theorem R_pair (f g : Poly a b) :
    R G (wz*f*rev g) = pairing G (ordered G f) (ordered G g) := by
  have hx : xi ∣ (wz*f*rev g) := ⟨eta*f*rev g,by unfold wz xi eta; ring⟩
  have hy : eta ∣ (wz*f*rev g) := ⟨xi*f*rev g,by unfold wz xi eta; ring⟩
  rw [split_R,row_zero G hx,diag_zero hx,col_zero G hy,add_zero,add_zero,add_zero,
    active_fold,active_fold,← sum_add_distrib]
  change _ = ∑ z : ↥(crossings G), scale z.val *
    (atPair z.val.1 z.val.2 f * atPair z.val.2 z.val.1 g +
     atPair z.val.2 z.val.1 f * atPair z.val.1 z.val.2 g)
  refine sum_congr rfl fun z _ => ?_
  simp only [rev_at,at_mul]
  simp [wt,scale,atPair,wz]
  ring

#print axioms R_col
#print axioms R_pair
end
end Harborth.ThreeOdd47.Slot
