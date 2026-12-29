import TwoEven47ExchangeSlot
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Harborth.TwoEven47.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

theorem weight_w (D : B1 a d) (p : A a) (q : A d) (r : A a) (t : A d) :
    scalar (w D p q r t) = w (graph D) q p t r := by
  simp only [w,weight,bit,graph,map_mul,map_add,map_prod,map_inv₀,sx,uy,sf]
  simp [edge,side]
  ring

theorem mapped (D : B1 a d) (L : Slot a d) : scalar (M D L) = M (graph D) (act L) := by
  simp only [M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,weight_w]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  rfl

theorem wz_act : act (wz a d) = wz d a := by
  funext p q r t
  change scalar ((s p + s r)*(u q + u t)) = _
  rw [map_mul,map_add,map_add,sx,sx,uy,uy,mul_comm]
  rfl

theorem eta_act : act (eta a d) = Special.xi d a := by
  funext p q r t
  change scalar (u q + u t) = _
  rw [map_add,uy,uy]
  rfl

theorem V_act : act (Positive.V a d) = Positive.V d a := by
  funext p q r t
  change scalar (s r * u t) = _
  rw [map_mul,sx,uy,mul_comm]
  rfl

theorem tail_act (i j : ℕ) (e : ℕ → Slot d a) :
    act (Positive.tail j i (fun k => act.symm (e k))) = Positive.tail j i e := by
  simp only [Positive.tail,map_sum,map_mul,map_pow,V_act,RingEquiv.apply_symm_apply]

def ready {D : B1 a d} {z : ℕ → Slot d a} (h : ReadyA (graph D) j z) :
    ReadyB D j (fun k => act.symm (z k)) where
  e k := act.symm (h.e k)
  same i hi := congrArg act.symm (h.same i hi)
  correction := by
    rw [← map_add]
    exact back_span (fun _ he => he) h.correction
  tests i hi f hf := by
    apply scalar.injective
    rw [mapped,map_zero,map_mul act,map_mul act,wz_act,tail_act,act_mono]
    exact h.tests i hi (turn f) hf
  general i hi L hl hz := by
    apply scalar.injective
    rw [mapped,map_zero,map_mul act,map_mul act,eta_act,tail_act]
    refine h.general i hi _ (act_span (fun _ he => he) hl) ?_
    intro p q r
    change scalar (L p q r q) = 0
    rw [hz,map_zero]

#print axioms ready
end
end Harborth.TwoEven47.Exchange
