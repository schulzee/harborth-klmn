import Even47KeysIter
import Even47Bands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}
open Harborth.EvenStage.General

theorem split_columns (tw : Tower J U) (m : ℕ) :
    U m = ∑ n ∈ range (2*d), columnFactor a d m n * bandSlot a d n J := by
  obtain ⟨S,f,hs,rep⟩ := span_repr (show J ∈ spanOf (colCap d) by rw [← tw.start];exact tw.cap 0)
  rw [tw.unique (parts_tower S f hs rep),rep]
  simp only [parts,map_sum,map_smul,mul_sum,mul_smul_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro z hz
  have lt : z.u < 2*d := by have := hs z hz; unfold colCap at this;omega
  rw [sum_eq_single_of_mem z.u (mem_range.mpr lt)]
  · rw [bandSlot_mono lt,if_pos rfl]
    apply congrArg (f z • ·)
    funext k r b t
    simp only [Pi.mul_apply,columnFactor,columnPart,mono,pow_zero];ring
  · intro n _ ne;rw [bandSlot_mono lt,if_neg ne,mul_zero,smul_zero]

theorem rowBand_high_zero (hQ : Shape 0 Q) {n : ℕ} (big : a+min a d ≤ n+1) :
    rowBandSlot a d n Q = 0 := by
  conv_lhs => rw [← restore hQ.box]
  rw [map_sum]
  apply sum_eq_zero;intro z hz
  by_cases nz : decode a d z Q = 0
  · rw [nz,zero_smul,map_zero]
  have := (hQ.caps z.u z.v).bounds (s:=z.s) (y:=z.y) nz
  rw [map_smul,rowBandSlot_mono (by omega),if_neg (by omega),smul_zero]

theorem rowStrip_split (ha : 0 < a) (g : Ready D ha i J) :
    rowTail a d J = ∑ t ∈ Icc 1 (level a d), rightTail a d i (a-1+t) *
      rowBandSlot a d (a-1+t) (wSlot a d ^ i * J) := by
  have sh := first_shape g.original
  rw [← rowTail_iter g.shape.box,split_rows sh.box]
  symm
  refine Eq.trans (b:=∑ n ∈ (Icc 1 (level a d)).image (fun t => a-1+t),
    rightTail a d i n * rowBandSlot a d n (wSlot a d ^ i * J)) ?_ ?_
  · rw [sum_image (by intro x _ y _ e; exact Nat.add_left_cancel e)]
  apply sum_subset
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    simp only [mem_Icc,level] at ht; rw [mem_range]; omega
  · intro n hn hne
    by_cases lo : n < a
    · simp [rightTail,show n-a-i=0 by omega]
    have big : a+min a d ≤ n+1 := by
      by_contra! lt
      exact hne (mem_image.mpr ⟨n-(a-1),mem_Icc.mpr (by unfold level;omega),by omega⟩)
    rw [rowBand_high_zero sh big,mul_zero]


#print axioms split_columns
#print axioms rowStrip_split
end
end Harborth.Even47.Ordered
