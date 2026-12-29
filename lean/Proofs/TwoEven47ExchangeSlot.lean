import TwoEven47ExchangeBase
import TwoEven47GridAPI
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

def turn (e : Powers) : Powers := ⟨e.s,e.u,e.y,e.v⟩

def act : Slot a d ≃+* Slot d a where
  toFun L p q r t := scalar (L q p t r)
  invFun L q p t r := scalar.symm (L p q r t)
  left_inv L := by funext q p t r; exact scalar.symm_apply_apply _
  right_inv L := by funext p q r t; exact scalar.apply_symm_apply _
  map_mul' L R := by funext p q r t; exact map_mul scalar _ _
  map_add' L R := by funext p q r t; exact map_add scalar _ _

theorem act_smul (c : K a d) (L : Slot a d) : act (c • L) = scalar c • act L := by
  funext p q r t
  exact map_mul scalar c _

theorem act_mono (e : Powers) : act (mono (a:=a) (d:=d) e) = mono (turn e) := by
  funext p q r t
  simp only [act,RingEquiv.coe_mk,Equiv.coe_fn_mk,mono,turn,map_mul,map_pow,uy,sx]
  ring

theorem act_span {P Q : Powers → Prop} (h : ∀ e, P e → Q (turn e))
    {L : Slot a d} (hl : L ∈ spanOf P) : act L ∈ spanOf Q := by
  induction hl using Submodule.span_induction with
  | mem v hv => obtain ⟨e,he,rfl⟩ := hv; rw [act_mono]; exact mon_mem _ (h _ he)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact add_mem ih ik
  | smul c _ _ ih => rw [act_smul]; exact Submodule.smul_mem _ _ ih

theorem back_span {P Q : Powers → Prop} (h : ∀ e, P e → Q (turn e))
    {L : Slot d a} (hl : L ∈ spanOf P) : act.symm L ∈ spanOf Q := by
  induction hl using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    rw [show act.symm (mono (a:=d) (d:=a) e) = mono (turn e) from
      act.injective (by rw [RingEquiv.apply_symm_apply,act_mono]; rfl)]
    exact mon_mem _ (h _ he)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact add_mem ih ik
  | smul c v _ ih =>
    rw [show act.symm (c • v) = scalar.symm c • act.symm v from
      act.injective (by rw [act_smul,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply])]
    exact Submodule.smul_mem _ _ ih

theorem sf (x : F) : scalar (algebraMap F (K a d) x) = algebraMap F (K d a) x := by
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) x with rfl|rfl <;> simp

#print axioms back_span
end
end Harborth.TwoEven47.Exchange
