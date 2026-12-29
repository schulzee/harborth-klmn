import Even47MatchHBounds

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i j n t c : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

theorem match_band_horizontal (g : Ready D ha i J) (hc : 0 < c) (cd : c ≤ d)
    {X : Slot a d} (h : X ∈ spanOf (fun e => e.s < a ∧ e.v < d+c ∧ e.y+1 < a)) :
    pairH D (wSlot a d * Yslot a d * bandSlot a d (d-1+c) J) X = 0 := by
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have eq := horizontal_band g.shape (g.horizontal (hc.trans_le cd)) hc cd hz.1 hz.2.1
      (show z.y+1 < a+c by omega)
    refine Eq.trans ?_ ((congrArg ((∑ k : A d, weight (u (a:=a)) k * u k ^ z.u) * ·) eq).trans
      (mul_zero _))
    change HH D _ = _
    simp only [HH,ht,Limits.horizontal,mul_sum]
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro b _
    rw [sum_mul]
    apply sum_congr rfl; intro k _
    simp only [Yslot,wSlot,Pi.mul_apply,mono,bandSlot,LinearMap.coe_mk,AddHom.coe_mk,pow_succ]
    ring
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [map_smul,hx,smul_zero]

theorem match_horizontal (g : Ready D ha i J) (hi : i ≤ a) (hc : 0 < c) (cd : c ≤ d)
    (ht : 0 < t) (j : ℕ) :
    transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (zSlot a d * leftTail a d (j+1) (d-1+c) * bandSlot a d (d-1+c) J) =
    transferH D (wSlot a d ^ i * matchTail a d i (a-1+t) *
        rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (zSlot a d * leftTail a d (j+1) (d-1+c) * bandSlot a d (d-1+c) J) := by
  have h := match_band_horizontal g hc cd (match_bounds g hi ht c j)
  rw [add_mul,add_mul,map_add] at h
  symm
  refine Eq.trans ?_ ((CharTwo.add_eq_zero.mp h).trans ?_)
  all_goals
    simp only [transferH,pairH,LinearMap.coe_mk,AddHom.coe_mk]
    apply congrArg (HH D)
    ring

theorem match_horizontal_total (g : Ready D ha i J) (hi : i ≤ a) (hc : 0 < c) (cd : c ≤ d)
    (ht : 0 < t) (j : ℕ) :
    transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (columnFactor a d (2*j+1) (d-1+c) * bandSlot a d (d-1+c) J) =
    transferH D (wSlot a d ^ i * matchTail a d i (a-1+t) *
        rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (zSlot a d * leftTail a d (j+1) (d-1+c) * bandSlot a d (d-1+c) J) :=
  (match_column_rightTail g ht j c).trans (match_horizontal g hi hc cd ht j)

#print axioms match_band_horizontal
#print axioms match_horizontal
#print axioms match_horizontal_total
end
end Harborth.Even47.Ordered
