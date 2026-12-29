import TwoEven47GridMultiplier
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
def box (a d j : ℕ) (e : Path.Powers) : Prop :=
  e.s < a+j ∧ e.u < d+j ∧ e.y < a ∧ e.v ≤ d

theorem rational_zero (hn : Normalized f P) (hf : f ∈ specA D j) (hj : j ≤ a)
    (L : Slot a d) (hL : L ∈ spanOf (box a d j)) (hd : ∀ p q r, L q p q r = 0) :
    rational D (numerator P) L = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose W hw using fun q : A d => dual ((emb a d).injective.comp s_injective)
    (m:=a) (by omega) (fun i => (eps (K a d) * emb a d (u q))⁻¹ ^ i.val)
  let R := ∏ t : A d, emb a d (u t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
  suffices he : R * rational D (numerator P) L =
      eps (K a d) ^ (2*a-1) * ∑ q, ∑ p, ∑ r,
        emb a d (L q p q r) * c q p * W q r * (emb a d (u q))⁻¹ ^ d by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd]
  clear hd
  induction hL using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [reduce hn D e ha db,hc ⟨e.s,he⟩ ⟨e.u,hg⟩ ⟨d+e.y-e.v,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (eps (K a d) * emb a d (u q))⁻¹ ^ e.y =
        ∑ r : A a, emb a d (s r) ^ e.y * W q r := hw q ⟨e.y,ha⟩
    simp only [mono,map_mul,map_pow]
    calc
      _ = eps (K a d) ^ (2*a-1) * emb a d (s p) ^ e.s * emb a d (u q) ^ e.u * c q p *
          ((eps (K a d))⁻¹ ^ e.y * (emb a d (u q))⁻¹ ^ (d+e.y-e.v)) := by ring
      _ = _ := by
        rw [ThreeOdd47.Slot.Lim.pow_adjust _ _ ((map_ne_zero_iff _ (emb a d).injective).mpr (u_ne q))
          e.y e.v db,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey =>
    simp only [rational,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib] at *
    rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a d r * ·) ex using 1 <;>
      simp only [rational,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring

#print axioms rational_zero
end
end Harborth.TwoEven47.Positive
