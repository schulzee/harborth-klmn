import Even47StripTestBox
import Even47Strips
import Even47Both
import Even47PathSum

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Cube Limits Path
noncomputable section
variable {a d c : ℕ} {D : B1 a d}

abbrev Slot (a d : ℕ) := A d → A a → A d → A a → K a d
def rev (J : Slot a d) : Slot a d := fun i p q r => J q r i p
def wz (a d : ℕ) : Slot a d := fun i p q r => (s p+s r)*(u i+u q)
def mono (e : Powers) : Slot a d :=
  fun i p q r => u i ^ e.u * s p ^ e.s * u q ^ e.v * s r ^ e.y

def R (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun := slotSum D
  map_add' := by intros; simp [slotSum,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [slotSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def H (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun := viaSum D
  map_add' := by intros; simp [viaSum,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [viaSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def flipMap (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun := rev
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem mono_sum (M : Kernel (K a d) a d) (e : Powers) :
    (∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
      weight (s (d:=d)) r * weight (u (a:=a)) q * M p i r q * mono (a:=a) (d:=d) e i p q r) =
    pair M (mon s u e.s e.u) (mon s u e.y e.v) := by
  simp only [pair,applyGrid,mon,mono,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rev_mono (e : Powers) : rev (mono (a:=a) (d:=d) e) = mono e.flip := by
  funext i p q r
  simp only [mono,rev,Powers.flip]; ring

theorem mon_split (D : B1 a d) (e : Powers)
    (h : short a d e.s e.u ∨ short a d e.y e.v) :
    R D (mono e) = H D (mono e) + H D (rev (mono e)) := by
  rw [rev_mono]
  change slotSum D _ = viaSum D _ + viaSum D _
  unfold slotSum viaSum
  rw [mono_sum,mono_sum,mono_sum]
  exact Path.split D _ _ (h.imp (fun t => mon_cycle s_injective u_injective t.1 t.2)
    (fun t => mon_cycle s_injective u_injective t.1 t.2))

theorem via_cyclic (D : B1 a d) (e : Powers) (h : short a d e.s e.u) :
    H D (mono e) = 0 := by
  change viaSum D _ = 0
  unfold viaSum
  rw [mono_sum]
  exact via_zero D (mon_cycle s_injective u_injective h.1 h.2) _

#print axioms mon_split
#print axioms via_cyclic
end
end Harborth.Even47.Ordered
