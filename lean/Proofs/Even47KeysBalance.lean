import Even47KeysZero
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def balance (a e h : ℕ) : ℕ × ℕ :=
  if e < a ∧ h < a then (e,h) else ((e+h)/2,(e+h+1)/2)

theorem balance_sum (a e h : ℕ) : (balance a e h).1 + (balance a e h).2 = e+h := by
  unfold balance; split <;> simp only <;> omega

theorem balance_lt (hn : e+h+2 ≤ 2*a) : (balance a e h).1 < a ∧ (balance a e h).2 < a := by
  unfold balance; split <;> simp only <;> omega

def balanced (a : ℕ) (z : Powers) : Powers :=
  ⟨z.u,(balance a z.s (z.y+1)).1,z.v,(balance a z.s (z.y+1)).2⟩

def pairH (D : B1 a d) (V : Slot a d) : Slot a d →ₗ[K a d] K a d where
  toFun X := HH D (V * X)
  map_add' := hh_split D V
  map_smul' := by
    intros
    simp only [HH,Limits.horizontal,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairH_mono (D : B1 a d) (V : Slot a d) (z : Powers) :
    pairH D V (mono z) = hmon D V z.u z.s z.v z.y := rfl

theorem tower_w {U : ℕ → Slot a d} (tw : Tower J U) :
    Tower (wSlot a d * J) (fun j => wSlot a d * U j) := by
  refine ⟨by rw [tw.start],?_,?_⟩
  · intro j
    have c := tw.cap j
    generalize U j = V at c ⊢
    induction c using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨z,hz,rfl⟩ := hz
      have eq : wSlot a d * mono z =
          mono ⟨z.u,z.s+1,z.v,z.y⟩ + mono ⟨z.u,z.s,z.v,z.y+1⟩ := by
        funext b r k t
        simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]; ring
      rw [eq];apply Submodule.add_mem <;> apply mon_mem <;> exact hz
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul x y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  · intro j
    conv_lhs => rw [tw.div j]
    rw [mul_add,mul_left_comm];rfl

theorem hmon_slide {U : ℕ → Slot a d} (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (hp : p < d) (hq : q+p < 2*d) (he : e < a) (hh : h < a) :
    hmon D (U m) p (e+1) q h = hmon D (U m) p e q (h+1) := by
  have z := descend_zero (tower_w tw) (c:=0) tests (m:=m) hp.le (by omega) he hq hh
  apply CharTwo.add_eq_zero.mp
  unfold hmon at *
  rw [← hh_split]
  refine Eq.trans (congrArg (HH D) ?_) z
  funext k r b t
  simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]; ring

#print axioms balance_sum
#print axioms hmon_slide
end
end Harborth.Even47.Ordered
