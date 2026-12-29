import SpokeMoment
import SpokeOnePack
import ParallelSmallOddSeries

namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.BasePaper.Spoke.One Finset
noncomputable section
variable {K V I : Type} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  {h b : ℕ} (x : Fin (2*h+1) → K) (k : I → ℕ) (W : I → I → K)

def radial (u : I → I → V) (i l : Fin (2*h+1)) : V :=
  ∑ p, ∑ q, (W p q * x i ^ k p * x l ^ k q) • u p q

variable {x} (hx : Function.Injective x)
  (bound : ∀ p q, W p q ≠ 0 → k p + k q ≤ 2*h)
include hx bound

theorem radial_inj (j : I → Fin (b+2))
    (key : ∀ p q, j p = j q → k p = k q → p = q)
    (zero : ∀ i l, radial x k W (fun p q => monoBiv (K:=K) (j p) (j q)) i l = 0) : W = 0 := by
  let A (r s : Fin (2*h+1)) := pack j k W r.val s.val
  have z (i l : Fin (2*h+1)) : series (fun r => series (A r) (x l)) (x i) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    rw [← map_zero f, ← zero i l]
    unfold series A radial
    rw [contract₂,map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [map_smul,smul_eq_mul]
    by_cases a : W p q = 0
    · simp [a]
    have t := bound p q a
    rw [if_pos (by omega)]
    ring
  have v (r s : Fin (2*h+1)) : A r s = 0 := by
    apply series_inj hx le_rfl (c := A r) _ s
    exact fun l => series_inj hx le_rfl (c := fun r => series (A r) (x l)) (fun i => z i l) r
  funext p q
  by_contra ne
  have t := bound p q ne
  have e : pack j k W (k p) (k q) = 0 := v ⟨k p,by omega⟩ ⟨k q,by omega⟩
  exact ne ((pack_entry j k W key p q).symm.trans (by rw [e]; rfl))

theorem radial_total (u : I → I → V) (r s : ℕ) (hrs : r+s < 2*h) :
    moment x (radial x k W u) r s = 0 := by
  have eq (i l : Fin (2*h+1)) (p q : I) :
      wt x r i • wt x s l • (W p q * x i ^ k p * x l ^ k q) • u p q =
      (wt x r i * x i ^ k p) • (wt x s l * x l ^ k q) • W p q • u p q := by
    simp only [smul_smul]; congr 1; ring
  simp only [moment,radial,smul_sum,eq]
  simp_rw [sum_comm (s := (univ : Finset (Fin (2*h+1)))) (t := (univ : Finset I))]
  refine sum_eq_zero fun p _ => ?_
  refine sum_eq_zero fun q _ => ?_
  by_cases a : W p q = 0
  · simp [a]
  have := bound p q a
  simp_rw [← smul_sum,← sum_smul]
  by_cases t : r + k p < 2*h
  · rw [weight_power hx _ _ t.le,if_neg t.ne,zero_smul]
  · have z : s + k q < 2*h := by omega
    rw [weight_power hx _ _ z.le,if_neg z.ne,zero_smul,smul_zero]

#print axioms radial_inj
#print axioms radial_total
end
end Harborth.ParallelSmallOdd
