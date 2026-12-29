import Even47KeysMove
import Even47SwapH
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}

theorem horizontal_cut (hd : 0 < d) (g : Ready D ha i J) (tw : Tower J U)
    (pr : Prior D J U (j+1)) (S : Finset Powers) (f : Powers → K a d)
    (hs : ∀ z ∈ S, tailCap a d z) (rep : U (j+1) = ∑ z ∈ S, f z • mono z) :
    (∑ z ∈ S with z.v < z.u, f z * testPair D (U j) z.u z.v
      (balanced a z).s (balanced a z).y) + HH D (Yslot a d * U (j+1) * U j) =
      HH D (wSlot a d * Yslot a d * rowTail a d (U (j+1)) * U j) := by
  have ts := g.horizontal hd
  rw [missing tw ts j S f (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩)
    (divisions hd tw g.alt pr _ le_rfl) rep]
  have eq : (∑ z ∈ S, f z * hmon D (U j) z.u (balanced a z).s z.v (balanced a z).y) =
      pairH D (U j) (Yslot a d * U (j+1) + wSlot a d * Yslot a d * rowTail a d (U (j+1))) := by
    rw [rep,map_sum,mul_sum,mul_sum,← sum_add_distrib,map_sum]
    apply sum_congr rfl; intro z hz
    have t := hs z hz
    rw [map_smul,mul_smul_comm,mul_smul_comm,← smul_add,map_smul,smul_eq_mul,
      ← clipped_tail z (by have := t.2.1;omega),clipped_eval tw ts j z t,pairH_mono]
    rfl
  rw [eq,map_add,add_right_comm]
  change HH D (U j * _) + _ + HH D (U j * _) = _
  rw [mul_comm (U j),CharTwo.add_self_eq_zero,zero_add,mul_comm (U j)]

#print axioms horizontal_cut
end
end Harborth.Even47.Ordered
