import Even47KeysBalance
import Even47CompareTests
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def foldRow (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun V := fun k r b t =>
    ∑ n ∈ range (2*a), (∑ x, recover (s (d:=d)) n x * V k x b x) *
      s r ^ ((n+1)/2) * s t ^ ((n+2)/2)
  map_add' := by
    intros;funext k r b t
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  map_smul' := by
    intros;funext k r b t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def mid (z : Powers) : Powers := ⟨z.u,(z.s+z.y+1)/2,z.v,(z.s+z.y+2)/2⟩

theorem fold_mono (z : Powers) (hz : z.s+z.y < 2*a) :
    foldRow a d (mono z) = mono (mid z) := by
  funext k r b t
  have ev (n : ℕ) :
      (∑ x, recover (s (d:=d)) n x * (mono z : Slot a d) k x b x) =
      (if n=z.s+z.y then 1 else 0) * u k ^ z.u * u b ^ z.v := by
    rw [← recover_power (s_injective (d:=d)) n hz]
    simp only [mono,pow_add,sum_mul]
    apply sum_congr rfl; intro x _;ring
  simp only [foldRow,LinearMap.coe_mk,AddHom.coe_mk,ev]
  rw [sum_eq_single_of_mem (z.s+z.y) (mem_range.mpr hz)]
  · simp only [if_true,mono,mid];ring
  · intro n _ ne; simp [ne]

theorem hmon_move {U : ℕ → Slot a d} (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (hp : p < d) (hq : q+p < 2*d) {b t : ℕ} (he : e < a) (hh : h < a)
    (hb : b < a) (ht : t < a) (hle : b ≤ e) (hs : e+h=b+t) :
    hmon D (U m) p e q h = hmon D (U m) p b q t := by
  induction e generalizing h with
  | zero => rw [show b=0 by omega,show t=h by omega]
  | succ e ih =>
    by_cases eq : b=e+1
    · rw [eq,show t=h by omega]
    rw [hmon_slide tw tests m hp hq (by omega : e < a) hh]
    exact ih (by omega) (by omega) (by omega) (by omega)

theorem fold_balanced {U : ℕ → Slot a d} (tw : Tower J U)
    (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ) (z : Powers)
    (hp : z.u < d) (hc : colCap d z) (hz : z.s+z.y+3 ≤ 2*a) :
    pairH D (U m) (foldRow a d (mono z)) =
      hmon D (U m) z.u (balanced a z).s z.v (balanced a z).y := by
  rw [fold_mono z (by omega),pairH_mono]
  have b := balance_lt (a:=a) (e:=z.s) (h:=z.y+1) (by omega)
  have t := balance_sum a z.s (z.y+1)
  unfold colCap at hc
  simp only [mid,balanced]
  rcases le_total (balance a z.s (z.y+1)).1 ((z.s+z.y+1)/2) with hl|hl
  · apply hmon_move tw tests m hp <;> omega
  · symm; apply hmon_move tw tests m hp <;> omega

#print axioms fold_balanced
end
end Harborth.Even47.Ordered
