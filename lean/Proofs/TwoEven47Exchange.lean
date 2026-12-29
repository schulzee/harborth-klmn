import TwoEven47ExchangeReady
import TwoEven47ExchangeLimit

/-! R95 §6. Transport normalized lifts under axis exchange, without assuming
that the exchanged correction belongs to any additional radical. -/
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Harborth.TwoEven47.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000

variable {D : B1 a d}

def carry (L : ↥(limA (graph D) j) →ₗ[K d a] Slot d a) :
    ↥(limB D j) →ₗ[K a d] Slot a d where
  toFun x := act.symm (L (forward x))
  map_add' x y := by
    have e : forward (x + y) = forward x + forward y := by
      apply Subtype.ext
      funext i
      exact map_add scalar _ _
    rw [e,map_add,map_add]
  map_smul' c x := by
    have e : forward (c • x) = scalar c • forward x := by
      apply Subtype.ext
      funext i
      exact map_mul scalar c _
    apply act.injective
    rw [e,map_smul,RingHom.id_apply,act_smul,RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]

def level (j : Level a d) : Level d a := ⟨j.val,by rw [min_comm]; exact j.property⟩

theorem top_inj (A : ALifts D) (hd : 0 < d) (j : Level a d) :
    Function.Injective (A.eA j j.val) := by
  intro x y h
  have e := A.topA j (x-y)
  rw [map_sub,h,sub_self] at e
  exact sub_eq_zero.mp (Subtype.ext (read_A (x-y).property hd e.symm))

def build (ha : 0 < a) (A : ALifts (graph D)) : BLifts D where
  eB j i := carry (A.eA (level j) i)
  shapeB j i hi x := back_span (fun _ he => he) (A.shapeA (level j) i hi (forward x))
  topB j := fun _ _ h => forward_inj (top_inj A ha (level j) (act.symm.injective h))
  readyB j x := ready (A.readyA (level j) (forward x))

end
end Harborth.TwoEven47.Exchange

namespace Harborth.TwoEven47.Positive
open Even47
variable {a d : ℕ}

theorem exchange (make : ∀ {a d}, 2 ≤ a → 2 ≤ d → ∀ D : B1 a d, Nonempty (ALifts D))
    (ha : 2 ≤ a) (hd : 2 ≤ d) (D : B1 a d) : Nonempty (BLifts D) := by
  obtain ⟨A⟩ := make hd ha (Exchange.graph D)
  exact ⟨Exchange.build (by omega) A⟩

#print axioms exchange
end Harborth.TwoEven47.Positive
