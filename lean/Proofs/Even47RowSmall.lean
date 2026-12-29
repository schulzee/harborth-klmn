import Even47MatchRows
import Even47MatchColumn
import Even47KeysBands
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def smallRow (a : ℕ) (e : Powers) := e.s ≤ a

theorem small_row_tail (h : J ∈ spanOf (totalBox a d i)) :
    J + wSlot a d * rowTail a d J ∈ spanOf (smallRow a) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    unfold totalBox at he
    rw [rowTail_mono e (by omega)]
    by_cases lo : e.s ≤ a
    · have hz : (fun k r b t => u k ^ e.u * tailAtom a (d:=d) (s r) (s t) e.s *
          u b ^ e.v * s t ^ e.y : Slot a d) = 0 := by
        funext k r b t;simp [tail_low _ _ lo]
      rw [hz,mul_zero,add_zero]
      exact mon_mem _ lo
    have eq : mono (a:=a) (d:=d) e + wSlot a d * (fun k r b t =>
        u k ^ e.u * tailAtom a (s r) (s t) e.s * u b ^ e.v * s t ^ e.y) =
        mono ⟨e.u,a,e.v,e.y+(e.s-a)⟩ := by
      funext k r b t
      simp only [Pi.add_apply,Pi.mul_apply,mono,wSlot,pow_add]
      linear_combination u k ^ e.u * u b ^ e.v * s t ^ e.y *
        tail_high (d:=d) (s r) (s t) (show a ≤ e.s by omega)
    rw [eq]
    exact mon_mem _ le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,mul_add,add_add_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,mul_smul_comm,← smul_add]
    exact Submodule.smul_mem _ _ hx

theorem band_cap (h : Shape i J) {n : ℕ} (hn : d ≤ n) :
    bandSlot a d n J ∈ spanOf (fun e => e.s+5+i ≤ a) := by
  rw [← restore h.box,map_sum]
  apply Submodule.sum_mem
  intro e he
  by_cases z : decode a d e J = 0
  · simp [z]
  have g := h.caps e.u e.v
  have t : slice J e.u e.v e.s e.y ≠ 0 := z
  have b := g.bounds t
  rw [map_smul,bandSlot_mono (by omega)]
  apply Submodule.smul_mem
  split
  · rename_i eq
    obtain ⟨_,_,_,_,w⟩ := g.high t (j:=1) (by decide) (by omega)
    exact mon_mem _ w.aCap
  exact Submodule.zero_mem _

#print axioms small_row_tail
#print axioms band_cap
end
end Harborth.Even47.Ordered
