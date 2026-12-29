import Even47VerticalTotal
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Limits

def VV (D : B1 a d) : Slot a d →ₗ[K a d] K a d where
  toFun L := vertical D (fun b t r => ∑ p, weight (s (d:=d)) p * L b p t r)
  map_add' := by intros; simp [vertical,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [vertical,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem components (D : B1 a d) (J : Slot a d) : H D J = HH D J + VV D J :=
  via_free D J

def leftTail (a d j n : ℕ) : Slot a d :=
  ∑ b ∈ range (n+1-d-2*j), ((2*j-1+b).choose b : K a d) • mono ⟨n-2*j-b,0,b,0⟩

def bandSlot (a d n : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun Q := fun _ p t r => band Q n p t r
  map_add' := by intros;funext b p t r;simp [band,mul_add,sum_add_distrib]
  map_smul' := by
    intros;funext b p t r
    simp only [band,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bandSlot_mono {e : Powers} (h : e.u < 2*d) (n : ℕ) :
    bandSlot a d n (mono e) = if n = e.u then mono ⟨0,e.s,e.v,e.y⟩ else 0 := by
  funext b p t r
  have eq := recover_power (u_injective (a:=a) (d:=d)) n h
  simp only [bandSlot,LinearMap.coe_mk,AddHom.coe_mk,band,mono]
  split <;> rename_i he
  · rw [if_pos he] at eq
    simp only [mono,pow_zero,← eq,sum_mul,mul_assoc]
  · rw [if_neg he] at eq
    rw [Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,
      ← mul_zero (s (d:=d) p ^ e.s * u t ^ e.v * s r ^ e.y),← eq,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem tail_mono (D : B1 a d) (J : Slot a d) (j : ℕ) (z : Powers) :
    VV D (zSlot a d * J * Yslot a d * leftTail a d j z.u * mono ⟨0,z.s,z.v,z.y⟩) =
      tailV D J j z := by
  simp only [leftTail,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,map_sum,
    map_smul,smul_eq_mul,tailV]
  refine sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  simp only [VV,VM,LinearMap.coe_mk,AddHom.coe_mk]
  apply congrArg (vertical D)
  funext k q r
  apply sum_congr rfl; intro p _
  simp only [Pi.mul_apply,zSlot,Yslot,mono,pow_add,pow_zero,pow_one];ring

#print axioms bandSlot_mono
#print axioms tail_mono
end
end Harborth.Even47.Ordered
