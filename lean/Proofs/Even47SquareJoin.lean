import Even47JoinBands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def MixedZero (D : B1 a d) (ha : 0 < a) :=
  ∀ X ∈ W D ha, ∀ i j c t : ℕ, i ≤ a → 0 < j →
    c ∈ Icc 1 (level a d) → t ∈ Icc 1 (level a d) →
    H D (wz a d * Yslot a d * leftTail a d j (d-1+c) * matchTail a d i (a-1+t) *
      bandSlot a d (d-1+c) X * rowBandSlot a d (a-1+t) X) = 0

theorem match_each (aa : 2 ≤ a) (mix : MixedZero D ha) (g : Ready D ha i J)
    {c : ℕ} (hc : c ∈ Icc 1 (level a d)) (j : ℕ) :
    bandTotal D J (j+1) (d-1+c) =
      ∑ t ∈ Icc 1 (level a d),
        transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
          (columnFactor a d (2*j+1) (d-1+c) * bandSlot a d (d-1+c) J) := by
  have cp : 0 < c := (mem_Icc.mp hc).1
  by_cases hi : i ≤ a
  · rw [match_vertical_total aa g hi cp]
    apply sum_congr rfl;intro t ht
    have z := mix _ g.original i (j+1) c t hi (by omega) hc ht
    rw [← joint_original,components] at z
    have cd := (mem_Icc.mp hc).2
    unfold level at cd
    exact (CharTwo.add_eq_zero.mp z).symm.trans
      (match_horizontal_joint g hi cp (by omega) (mem_Icc.mp ht).1 j).symm
  · simp [bandTotal,band_late g (by omega) cp,transferH,HH,Limits.horizontal]

theorem square_of_mixed (aa : 2 ≤ a) (dd : 2 ≤ d) (mix : MixedZero D ha) :
    SquareStep D ha := by
  intro i J g U tw j hj pr
  obtain ⟨S,f,hs,rep⟩ := span_repr (tower_tailCap g.shape tw (j+1))
  have v := square_vertical (by omega) g tw pr S f (fun z hz => (hs z hz).total) rep
  have h := horizontal_total g tw hj pr S f hs rep
  rw [bands_vertical D _ g.shape] at v
  suffices Compare.square D s u (slices U) (j+1) + balancedSum D (U j) S f =
      HH D (Yslot a d * U (j+1) * U j) + balancedSum D (U j) S f from add_right_cancel this
  rw [v,add_comm (HH _ _)]
  unfold balancedSum
  rw [h]
  exact sum_congr rfl fun c hc => match_each aa mix g hc j

#print axioms square_of_mixed
end
end Harborth.Even47.Ordered
