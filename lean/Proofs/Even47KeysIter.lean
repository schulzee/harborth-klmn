import Even47KeysRows
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}
open Harborth.EvenStage.General

theorem rowTail_kill (ha : 0 < a) (V : A d → A d → A a → K a d) :
    rowTail a d (fun k r b t => s r ^ a * V k b t) = 0 := by
  funext k r b t
  have ev (n : ℕ) : (∑ x, recover s n x * (s x ^ a * V k b t)) =
      (if n=a then 1 else 0) * V k b t := by
    rw [← recover_power (s_injective (d:=d)) n (by omega : a < 2*a)]
    simp only [sum_mul,mul_assoc]
  simp only [rowTail,LinearMap.coe_mk,AddHom.coe_mk,ev,Pi.zero_apply]
  apply sum_eq_zero;intro n _
  split
  · next e => rw [e,tail_low _ _ le_rfl,mul_zero]
  · simp

theorem rowFactor_drop {n : ℕ} (hn : n < 2*a) (i p q h : ℕ) :
    rowTail a d (rowFactor a d i n * mono ⟨p,0,q,h⟩) =
      rowFactor a d (i+1) n * mono ⟨p,0,q,h⟩ := by
  let V := fun (k b : A d) (t : A a) =>
    atomPart i (n-a) (s (d:=d) t) (s t) * u k ^ p * u b ^ q * s t ^ h
  have eq : rowFactor a d i n * mono ⟨p,0,q,h⟩ =
      wSlot a d * (rowFactor a d (i+1) n * mono ⟨p,0,q,h⟩) +
        (fun k r b t => s r ^ a * V k b t) := by
    funext k r b t
    simp only [Pi.add_apply,Pi.mul_apply,wSlot,rowFactor,mono,pow_zero,V]
    rw [atom_div i (n-a) (s r)];ring
  rw [eq,map_add,rowTail_kill (by omega),add_zero,rowFactor_succ,rowTail_hi_sum hn]

theorem rowIter_mono (z : Powers) (hz : z.s < 2*a) (i : ℕ) :
    (rowTail a d)^[i+1] (mono z) = rightTail a d i z.s * mono ⟨z.u,0,z.v,z.y⟩ := by
  by_cases ha : a ≤ z.s
  · have h (m : ℕ) : (rowTail a d)^[m] (mono z) = rowFactor a d m z.s * mono ⟨z.u,0,z.v,z.y⟩ := by
      induction m with
      | zero =>
        rw [rowFactor_zero ha,Function.iterate_zero_apply]
        funext k r b t;simp only [mono,Pi.mul_apply,pow_zero];ring
      | succ j ih => rw [Function.iterate_succ_apply',ih,rowFactor_drop hz]
    rw [h,rowFactor_succ]
  · have z0 : rowTail a d (mono z) = 0 := by
      rw [rowTail_mono z hz]; funext k r b t
      rw [tail_low _ _ (by omega)];simp
    rw [Function.iterate_succ_apply,z0,Function.iterate_fixed (map_zero (rowTail a d))]
    simp [rightTail,show z.s-a-i=0 by omega]

theorem split_rows (h : J ∈ spanOf (totalBox a d 0)) (i : ℕ) :
    (rowTail a d)^[i+1] J = ∑ n ∈ range (2*a), rightTail a d i n * rowBandSlot a d n J := by
  rw [← Module.End.pow_apply]
  induction h using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have lt : z.s < 2*a := by unfold totalBox at hz; omega
    rw [Module.End.pow_apply,rowIter_mono z lt,sum_eq_single_of_mem z.s (mem_range.mpr lt)]
    · rw [rowBandSlot_mono lt,if_pos rfl]
    · intro n _ ne;rw [rowBandSlot_mono lt,if_neg ne,mul_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,mul_add,sum_add_distrib,hx,hy]
  | smul c x _ hx => simp only [map_smul,mul_smul_comm,hx,Finset.smul_sum]

#print axioms split_rows
end
end Harborth.Even47.Ordered
