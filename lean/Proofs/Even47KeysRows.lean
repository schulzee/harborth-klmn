import Even47KeysTransfer
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}
open Harborth.EvenStage.General

def rowBandSlot (a d n : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun Q := fun k _ b t => ∑ x, recover s n x * Q k x b t
  map_add' := by intros;funext k r b t;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros;funext k r b t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem rowBandSlot_mono {z : Powers} (h : z.s < 2*a) (n : ℕ) :
    rowBandSlot a d n (mono z) = if n = z.s then mono ⟨z.u,0,z.v,z.y⟩ else 0 := by
  funext k r b t
  have ev :
      (∑ x, recover s n x * (mono z : Slot a d) k x b t) =
      (if n=z.s then 1 else 0) * u k ^ z.u * u b ^ z.v * s t ^ z.y := by
    rw [← recover_power (s_injective (d:=d)) n h]
    simp only [mono,sum_mul]
    apply sum_congr rfl;intro x _;ring
  simp only [rowBandSlot,LinearMap.coe_mk,AddHom.coe_mk,ev]
  split <;> simp [mono]

def rightTail (a d i n : ℕ) : Slot a d :=
  ∑ b ∈ range (n-a-i), ((i+b).choose b : K a d) • mono ⟨0,n-(i+1)-b,0,b⟩

def columnFactor (a d m n : ℕ) : Slot a d := fun k _ b _ => atomPart m n (u k) (u b)

def rowFactor (a d m n : ℕ) : Slot a d :=
  fun _ r _ t => s r ^ a * atomPart m (n-a) (s r) (s t)

theorem rowFactor_succ (i n : ℕ) :
    rowFactor a d (i+1) n = rightTail a d i n := by
  funext k r b t
  by_cases lo : i+1 ≤ n-a
  · simp only [rightTail,rowFactor,atomPart,lo,if_true,polyPart,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mono,pow_zero,mul_sum,series,Nat.succ_ne_zero,
      if_false,Nat.add_sub_cancel,show n-a-(i+1)+1=n-a-i by omega]
    apply sum_congr rfl; intro w hw
    rw [mem_range] at hw
    rw [show n-(i+1)-w=a+(n-a-(i+1)-w) by omega,pow_add]
    ring
  · simp [rightTail,rowFactor,atomPart,lo,show n-a-i=0 by omega]

theorem rowFactor_zero {n : ℕ} (hn : a ≤ n) :
    rowFactor a d 0 n = mono ⟨0,n,0,0⟩ := by
  funext k r b t
  simp only [rowFactor,mono,atomPart,Nat.zero_le,if_true,Nat.sub_zero,polyPart]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [series_zero,← pow_add,Nat.add_sub_of_le hn]
  · intro w _ ne; simp [series,ne]

theorem rowTail_hi {n : ℕ} (hn : a ≤ n) (hn' : n+1 < 2*a) :
    rowTail a d (wSlot a d * mono ⟨p,n,q,h⟩) = mono ⟨p,n,q,h⟩ := by
  rw [rowTail_w _ hn',if_pos hn]

theorem rowTail_hi_sum {n : ℕ} (hn : n < 2*a) (i p q h : ℕ) :
    rowTail a d (wSlot a d * (rightTail a d i n * mono ⟨p,0,q,h⟩)) =
      rightTail a d i n * mono ⟨p,0,q,h⟩ := by
  simp only [rightTail,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul]
  apply sum_congr rfl; intro b hb
  rw [mem_range] at hb
  have ex : (mono ⟨0,n-(i+1)-b,0,b⟩ : Slot a d) * mono ⟨p,0,q,h⟩ =
      mono ⟨p,n-(i+1)-b,q,b+h⟩ := by
    funext k r x t; simp only [Pi.mul_apply,mono,pow_add,pow_zero];ring
  rw [ex,rowTail_hi (by omega) (by omega)]

#print axioms rowTail_hi_sum
end
end Harborth.Even47.Ordered
