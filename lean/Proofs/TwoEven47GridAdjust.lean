import TwoEven47GridExtended
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def low (a d : ℕ) (e : Powers) := e.y+2 ≤ a ∧ e.v < d

theorem adjust (hj : 0 < j) (e : Powers) (hs : e.s < a+j) (hy : e.y+2 ≤ a) :
    ∃ L ∈ spanOf (box a d j), L ∈ spanOf (low a d) ∧
      ∀ p q r, L q p q r = (mono ⟨e.u,e.s,e.v+1,e.y⟩ : Slot a d) q p q r := by
  obtain ⟨c,hc⟩ := interp_pow (u_injective (a:=a) (d:=d)) (e.u+(e.v+1))
  refine ⟨∑ r : A d, c r • mono ⟨r.val-(d-1),e.s,min r.val (d-1),e.y⟩,
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),?_⟩
  · simp only [box];omega
  · simp only [low];omega
  intro p q t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono]
  calc
    _ = (∑ r : A d, c r * u q ^ r.val) * (s p ^ e.s * s t ^ e.y) := by
      rw [sum_mul]
      apply sum_congr rfl; intro r _
      rw [← pow_add_of_sub_min (u (a:=a) q) r.val (d-1)]
      ring
    _ = _ := by rw [hc];simp only [pow_add];ring

theorem low_zero (hf : f ∈ specA D j) (hn : Normalized f P)
    {L : Slot a d} (h : L ∈ spanOf (low a d)) :
    M D (Special.xi a d * tail j j (raw P) * L) = 0 := by
  rw [tail_eq P le_rfl,Nat.sub_self,← num_correct hf hn 0 (by omega),add_mul,map_add]
  change M D (coeffs (numerator P) 0 * L) + _ = _
  rw [product_free D (coeff_mem P 0) h (by simp only [boxB,low,short]; intros;omega),
    product_free D (narrow_mem P (Nat.zero_le _)) h
      (by simp only [narrow,low,short];intros;omega),add_zero]

#print axioms low_zero
end
end Harborth.TwoEven47.Positive
