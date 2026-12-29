import Even47Truncate
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {Q : Slot a d}

def bandTotal (D : B1 a d) (J : Slot a d) (j : ℕ) (n : ℕ) :=
  VV D (zSlot a d * J * Yslot a d * leftTail a d j n * bandSlot a d n J)

theorem split_bands (D : B1 a d) (j : ℕ) (h : J ∈ spanOf (totalBox a d i)) :
    linearTest a d (tailV D Q j) J =
      ∑ n ∈ range (2*d), VV D (zSlot a d * Q * Yslot a d *
        leftTail a d j n * bandSlot a d n J) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨z,hz,rfl⟩ := he
    unfold totalBox at hz
    have hu : z.u < 2*d := by omega
    rw [linear_mono _ (by unfold totalBox;omega : totalBox a d 0 z),
      sum_eq_single_of_mem z.u (mem_range.mpr hu)]
    · rw [bandSlot_mono hu,if_pos rfl,tail_mono]
    · intro n _ ne;rw [bandSlot_mono hu,if_neg ne,mul_zero,map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,mul_add,sum_add_distrib,hx,hy]
  | smul c x _ hx => simp only [map_smul,mul_smul_comm,smul_eq_mul,hx,mul_sum]

theorem bandSlot_w (J : Slot a d) (n : ℕ) :
    bandSlot a d n (wSlot a d * J) = wSlot a d * bandSlot a d n J := by
  funext k p t r
  simp only [bandSlot,band,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,wSlot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bandSlot_orig (J : Slot a d) (n i : ℕ) :
    bandSlot a d n (wSlot a d ^ i * J) = wSlot a d ^ i * bandSlot a d n J := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,bandSlot_w,ih,mul_assoc]

theorem bands_vertical (D : B1 a d) (j : ℕ) (h : Shape i J) :
    linearTest a d (tailV D J j) J =
      ∑ c ∈ Icc 1 (level a d), bandTotal D J j (d-1+c) := by
  rw [split_bands D j h.box]
  have hd : d = 0 ∨ 0 < d := Nat.eq_zero_or_pos d
  rcases hd with hd|hd
  · simp [hd,level]
  symm
  refine Eq.trans (b:=∑ n ∈ (Icc 1 (level a d)).image (fun c => d-1+c), bandTotal D J j n) ?_ ?_
  · rw [sum_image (by intro x _ y _ e; exact Nat.add_left_cancel e)]
  apply sum_subset
  · intro n hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hn
    simp only [mem_Icc,level] at hc; rw [mem_range]; omega
  · intro n hn hne
    change bandTotal D J j n = 0
    by_cases lo : n < d
    · simp [bandTotal,leftTail,show n+1-d-2*j=0 by omega]
    have big : d+min a d ≤ n+1 := by
      by_contra! lt
      exact hne (mem_image.mpr ⟨n-(d-1),mem_Icc.mpr (by unfold level;omega),by omega⟩)
    have z : bandSlot a d n J = 0 := by
      have t := h.tight
      clear h
      induction t using Submodule.span_induction with
      | mem _ he =>
        obtain ⟨e,he,rfl⟩ := he
        unfold stageBox totalBox at he
        rw [bandSlot_mono (by omega),if_neg (by omega)]
      | zero => rw [map_zero]
      | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
      | smul c x _ hx => rw [map_smul,hx,smul_zero]
    simp [bandTotal,z]


#print axioms bands_vertical
end
end Harborth.Even47.Ordered
