import Even47KeysOmit
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}

theorem transfer_sum (D : B1 a d) (V : Slot a d) (S : Finset ℕ) (f : ℕ → Slot a d) :
    transferH D V (∑ n ∈ S, f n) = ∑ n ∈ S, transferH D V (f n) :=
  map_sum (pairH D (wSlot a d * Yslot a d * V)) f S

theorem transfer_left (D : B1 a d) (V : Slot a d) (S : Finset ℕ) (f : ℕ → Slot a d) :
    transferH D (∑ n ∈ S, f n) V = ∑ n ∈ S, transferH D (f n) V := by
  unfold transferH
  rw [mul_sum]
  simp_rw [mul_comm _ V]
  exact map_sum (pairH D V) (fun n => wSlot a d * Yslot a d * f n) S

theorem band_big (sh : Shape i J) {n : ℕ} (big : d+min a d ≤ n+1) :
    bandSlot a d n J = 0 := by
  have t := sh.tight
  clear sh
  induction t using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨z,hz,rfl⟩ := he
    unfold stageBox totalBox at hz
    rw [bandSlot_mono (by omega),if_neg (by omega)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [map_smul,hx,smul_zero]

theorem transfer_bands (hd : 0 < d) (g : Ready D ha i J) (tw : Tower J U) (m : ℕ) :
    transferH D (rowTail a d J) (U m) =
      ∑ c ∈ Icc 1 (level a d), ∑ t ∈ Icc 1 (level a d),
        transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
          (columnFactor a d m (d-1+c) * bandSlot a d (d-1+c) J) := by
  rw [split_columns tw,transfer_sum]
  symm
  refine Eq.trans (b:=∑ n ∈ (Icc 1 (level a d)).image (fun c => d-1+c),
    transferH D (rowTail a d J) (columnFactor a d m n * bandSlot a d n J)) ?_ ?_
  · rw [sum_image (by intro x _ y _ e; exact Nat.add_left_cancel e)]
    apply sum_congr rfl; intro c _
    rw [rowStrip_split ha g,transfer_left]
  apply sum_subset
  · intro n hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hn
    simp only [mem_Icc,level] at hc; rw [mem_range]; omega
  · intro n _ hne
    by_cases lo : n < d
    · exact omit_low D g.shape lo m
    have big : d+min a d ≤ n+1 := by
      by_contra! lt
      exact hne (mem_image.mpr ⟨n-(d-1),mem_Icc.mpr (by unfold level;omega),by omega⟩)
    rw [band_big g.shape big,mul_zero]
    simp [transferH,HH,Limits.horizontal]

theorem horizontal_total (g : Ready D ha i J) (tw : Tower J U)
    (hj : j+1 ≤ level a d) (pr : Prior D J U (j+1)) (S : Finset Powers) (f : Powers → K a d)
    (hs : ∀ z ∈ S, tailCap a d z) (rep : U (j+1) = ∑ z ∈ S, f z • mono z) :
    (∑ z ∈ S with z.v < z.u, f z * testPair D (U j) z.u z.v
      (balanced a z).s (balanced a z).y) + HH D (Yslot a d * U (j+1) * U j) =
      ∑ c ∈ Icc 1 (level a d), ∑ t ∈ Icc 1 (level a d),
        transferH D (rightTail a d i (a-1+t) * rowBandSlot a d (a-1+t) (wSlot a d ^ i * J))
          (columnFactor a d (2*j+1) (d-1+c) * bandSlot a d (d-1+c) J) := by
  have hd : 0 < d := by unfold level at hj;omega
  refine (horizontal_cut hd g tw pr S f hs rep).trans ((transfer D tw (j+1) j).trans ?_)
  rw [show j+1+j = 2*j+1 by omega,transfer_bands hd g tw]

#print axioms horizontal_total
end
end Harborth.Even47.Ordered
