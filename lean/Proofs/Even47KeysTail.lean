import Even47KeysMissing
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def tailAtom (a : ℕ) (x y : K a d) : ℕ → K a d
  | 0 => 0
  | n+1 => x ^ n * (if a ≤ n then 1 else 0) + y * tailAtom a x y n

theorem tail_low {n : ℕ} (x y : K a d) (hn : n ≤ a) : tailAtom a x y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tailAtom,if_neg (by omega),ih (by omega)];ring

theorem tail_high {n : ℕ} (x y : K a d) (hn : a ≤ n) :
    (x+y) * tailAtom a x y n + x^n = x^a * y^(n-a) := by
  induction n,hn using Nat.le_induction with
  | base => simp [tail_low]
  | succ n hn ih =>
    rw [tailAtom,if_pos hn,show n+1-a=n-a+1 by omega,pow_succ,pow_succ]
    rw [← mul_assoc (x^a),← ih]
    ring_nf
    have hz : (2 : K a d) = 0 := by simpa using (CharP.cast_eq_zero (K a d) 2)
    simp [hz]

def rowTail (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun V := fun k r b t =>
    ∑ n ∈ range (2*a), (∑ x, recover s n x * V k x b t) * tailAtom a (s r) (s t) n
  map_add' := by
    intros;funext k r b t
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  map_smul' := by
    intros;funext k r b t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rowTail_mono (z : Powers) (hz : z.s < 2*a) :
    rowTail a d (mono z) = fun k r b t =>
      u k ^ z.u * tailAtom a (s r) (s t) z.s * u b ^ z.v * s t ^ z.y := by
  funext k r b t
  have ev (n : ℕ) :
      (∑ x, recover s n x * (mono z : Slot a d) k x b t) =
      (if n=z.s then 1 else 0) * u k ^ z.u * u b ^ z.v * s t ^ z.y := by
    rw [← recover_power (s_injective (d:=d)) n hz]
    simp only [mono,sum_mul]
    apply sum_congr rfl;intro x _;ring
  simp only [rowTail,LinearMap.coe_mk,AddHom.coe_mk,ev]
  rw [sum_eq_single_of_mem z.s (mem_range.mpr hz)]
  · simp only [if_true];ring
  · intro n _ ne; simp [ne]

theorem rowTail_w (z : Powers) (hz : z.s+1 < 2*a) :
    rowTail a d (wSlot a d * mono z) = if a ≤ z.s then mono z else 0 := by
  have eq : wSlot a d * mono z =
      mono ⟨z.u,z.s+1,z.v,z.y⟩ + mono ⟨z.u,z.s,z.v,z.y+1⟩ := by
    funext b r k t
    simp only [Pi.mul_apply,Pi.add_apply,wSlot,mono,pow_succ]; ring
  rw [eq,map_add,rowTail_mono _ hz,rowTail_mono ⟨z.u,z.s,z.v,z.y+1⟩ (show z.s < 2*a by omega)]
  funext k r b t
  simp only [Pi.add_apply,tailAtom,pow_succ]
  split <;> simp only [mono,Pi.zero_apply] <;> ring_nf <;>
    simp [show (2 : K a d) = 0 by simpa using (CharP.cast_eq_zero (K a d) 2)]

#print axioms rowTail_w
#print axioms tail_high
end
end Harborth.Even47.Ordered
