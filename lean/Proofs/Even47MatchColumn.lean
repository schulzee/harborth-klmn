import Even47KeysRows
import Even47KeysLaurent
import Even47Bands

/-! L9.22, column identity. Truncate after the extra division by u+v.
Only the weighted free moment is preserved. -/
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support Harborth.EvenStage.General
noncomputable section
variable {a d i j n t p q : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

theorem leftTail_moment (hp : p < d) (j n q : ℕ) (r : A a) (b : A d) (y : A a) :
    (∑ k : A d, weight u k * u k ^ p * leftTail a d (j+1) n k r b y * u b ^ q) =
      Compare.part (Compare.free u (u b)) (2*j+1+1) (n+p) q := by
  rw [Compare.part_expansion]
  simp only [leftTail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono,pow_zero,
    mul_one,mul_sum,sum_mul,Compare.series_coeff]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_subset (f:=fun w => ((2*j+1+w).choose w : K a d) *
    Compare.free u (u b) (n+p-(2*j+1+1)-w) (q+w))
    (range_mono (by omega : n+1-d-2*(j+1) ≤ n+p-(2*j+1))) ?_)
  · apply sum_congr rfl; intro w hw
    rw [mem_range] at hw
    rw [show n+p-(2*j+1+1)-w=p+(n-2*(j+1)-w) by omega,
      show 2*(j+1)-1=2*j+1 by omega]
    simp only [Compare.free,pow_add,mul_sum,sum_mul]
    apply sum_congr rfl; intro k _
    ring
  intro w hw hn
  simp only [mem_range] at hw hn
  rw [Compare.threshold u_injective (u b) _ _ (by omega),mul_zero]

theorem match_column_power (hp : p+2 ≤ d) (j n q : ℕ) (r : A a) (b : A d) (y : A a) :
    (∑ k : A d, weight u k * u k ^ p * columnFactor a d (2*j+1) n k r b y * u b ^ q) =
    ∑ k : A d, weight u k * u k ^ p *
      (zSlot a d * leftTail a d (j+1) n) k r b y * u b ^ q := by
  unfold columnFactor
  rw [atom_moment (by omega : p+2 ≤ 2*d),← Compare.part_rec,
    show n+p+1 = n+(p+1) by omega,
    ← leftTail_moment (by omega : p+1 < d) j n q r b y,
    ← leftTail_moment (by omega : p < d) j n (q+1) r b y,← sum_add_distrib]
  apply sum_congr rfl;intro k _
  simp only [Pi.mul_apply,zSlot,pow_succ];ring

theorem rowBandSlot_caps (h : J ∈ W D ha) (ht : 0 < t) :
    rowBandSlot a d (a-1+t) J ∈ spanOf (fun e => e.u+5 ≤ d ∧ e.s = 0 ∧
      e.v+t+5 ≤ d ∧ e.y+t+5 ≤ a) := by
  replace h := supported_W h
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨e,⟨k,hk⟩,rfl⟩ := hz
    have z := Support.bounds hk
    rw [rowBandSlot_mono (by omega)]
    split
    · rename_i hrow
      apply mon_mem
      change e.u+5 ≤ d ∧ 0 = 0 ∧ e.v+t+5 ≤ d ∧ e.y+t+5 ≤ a
      have rowEq : e.s + 1 = a + t := by omega
      clear z hrow
      cases k <;> simp only [allowed] at hk <;> omega
    exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx

#print axioms leftTail_moment
#print axioms match_column_power
#print axioms rowBandSlot_caps

theorem match_column_free (h : J ∈ W D ha) (ht : 0 < t)
    (j n : ℕ) (r : A a) (b : A d) (y : A a) :
    (∑ k, weight u k * rowBandSlot a d (a-1+t) J k r b y *
       columnFactor a d (2*j+1) n k r b y) =
    ∑ k, weight u k * rowBandSlot a d (a-1+t) J k r b y *
       (zSlot a d * leftTail a d (j+1) n) k r b y := by
  have m := rowBandSlot_caps h ht
  generalize rowBandSlot a d (a-1+t) J = V at m ⊢
  induction m using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    have q := match_column_power (by omega : e.u+2 ≤ d) j n e.v r b y
    refine Eq.trans ?_ ((congrArg (· * (s r ^ e.s * s y ^ e.y)) q).trans ?_)
    all_goals
      rw [sum_mul]
      apply sum_congr rfl;intro k _
      unfold mono;ring
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,hx,hy]
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (weight u _) c, mul_assoc c,← mul_sum,hx]

theorem match_column (g : Ready D ha i J) (ht : 0 < t) (j n : ℕ) (R : Slot a d)
    (hr : ∀ k k' p b y, R k p b y = R k' p b y) :
    transferH D (R * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (columnFactor a d (2*j+1) n * bandSlot a d n J) =
      transferH D (R * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (zSlot a d * leftTail a d (j+1) n * bandSlot a d n J) := by
  unfold transferH HH
  apply congrArg (Limits.horizontal D)
  funext p b y
  have m := match_column_free g.original ht j n p b y
  let C := wSlot a d b p b y * Yslot a d b p b y * R b p b y * band J n p b y
  refine Eq.trans ?_ ((congrArg (· * C) m).trans ?_)
  all_goals
    rw [sum_mul]
    apply sum_congr rfl; intro k _
    simp only [C,Pi.mul_apply,bandSlot,LinearMap.coe_mk,AddHom.coe_mk,wSlot,Yslot,hr k b p b y]
    ring

#print axioms match_column_free
#print axioms match_column


theorem match_column_rightTail (g : Ready D ha i J) (ht : 0 < t) (j c : ℕ) :
    transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (columnFactor a d (2*j+1) (d-1+c) * bandSlot a d (d-1+c) J) =
      transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
        (zSlot a d * leftTail a d (j+1) (d-1+c) * bandSlot a d (d-1+c) J) := by
  apply match_column g ht
  intro k k' p b y
  simp [rightTail,Finset.sum_apply,mono]

#print axioms match_column_rightTail
end
end Harborth.Even47.Ordered
