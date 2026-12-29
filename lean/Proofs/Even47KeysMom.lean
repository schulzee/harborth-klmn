import Even47KeysGrow
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

variable {U : ℕ → Slot a d}

def hmon (D : B1 a d) (J : Slot a d) (p e g h : ℕ) :=
  HH D (J * mono ⟨p,e,g,h⟩)

theorem hh_split (D : B1 a d) (V X Y : Slot a d) :
    HH D (V * (X+Y)) = HH D (V * X) + HH D (V * Y) := by
  simp only [HH,Limits.horizontal,Pi.mul_apply,Pi.add_apply,mul_add,sum_add_distrib]

theorem hmon_cm (D : B1 a d) (Q : Slot a d) (p e g h : ℕ) :
    hmon D (wSlot a d * Q) p e g h = ht D (cm Q p) e g h := by
  unfold hmon HH ht
  apply congrArg
  funext r b t
  simp only [cm,mul_sum,sum_mul]
  apply sum_congr rfl; intro k _
  simp only [mono,Pi.mul_apply,wSlot]; ring

theorem hmon_zero (D : B1 a d) (hc : J ∈ spanOf (colCap d)) (e g h : ℕ) :
    hmon D J 0 e g h = 0 := by
  have hz (r : A a) (b : A d) (t : A a) :
      ∑ k, weight u k * (J * mono ⟨0,e,g,h⟩ : Slot a d) k r b t = 0 := by
    rw [← mul_zero (s (d:=d) r ^ e * u (a:=a) b ^ g * s (d:=d) t ^ h : K a d),← short_free _ hc r t b,mul_sum]
    apply sum_congr rfl; intro k _
    simp only [Pi.mul_apply,mono,pow_zero]; ring
  simp only [hmon,HH,Limits.horizontal,hz,mul_zero,sum_const_zero]

theorem hmon_rec (D : B1 a d) (tw : Tower J U) (m p e g h : ℕ) (hp : p < d) :
    hmon D (U m) p e g h =
      hmon D (U (m+1)) (p+1) e g h + hmon D (U (m+1)) p e (g+1) h := by
  have eq : U m * mono ⟨p,e,g,h⟩ =
      U (m+1) * (mono ⟨p+1,e,g,h⟩ + mono ⟨p,e,g+1,h⟩) + remainder (U m) * mono ⟨p,e,g,h⟩ := by
    conv_lhs => rw [tw.div m]
    funext k r b t
    simp only [Pi.mul_apply,Pi.add_apply,mono,zSlot,pow_succ]; ring
  unfold hmon
  rw [eq,← hh_split]
  unfold HH
  apply congrArg; funext r b t
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  apply add_eq_left.mpr
  rw [← mul_zero (U m b r b t * s r ^ e * u b ^ g * s t ^ h),
    ← free (u_injective (a:=a) (d:=d)) (m:=p) (by omega),mul_sum]
  apply sum_congr rfl; intro k _
  simp only [Pi.mul_apply,remainder,mono]; ring

theorem hmon_low (D : B1 a d) (hQ : Shape i Q) (hp : p+min a d ≤ d)
    (e g h : ℕ) : hmon D (wSlot a d * Q) p e g h = 0 := by
  rw [hmon_cm]
  have hz : cm Q p = 0 := by
    have t := hQ.tight
    clear hQ
    induction t using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨z,hz,rfl⟩ := hz
      funext r b t
      change _ = (0 : K a d)
      rw [← mul_zero (s (d:=d) r ^ z.s * u b ^ z.v * s t ^ z.y),
        ← free (u_injective (a:=a) (d:=d)) (m:=z.u+p) (by unfold stageBox at hz; omega),mul_sum]
      apply sum_congr rfl; intro k _
      simp only [mono,pow_add]; ring
    | zero => funext r b t; simp [cm]
    | add X Y _ _ hX hY =>
      have add : cm (X+Y) p = cm X p + cm Y p := by
        funext r b t;simp [cm,mul_add,sum_add_distrib]
      rw [add,hX,hY,zero_add]
    | smul x X _ hX =>
      have sm : cm (x • X) p = x • cm X p := by
        funext r b t
        simp only [cm,Pi.smul_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl; intro k _; ring
      rw [sm,hX,smul_zero]
  simp [hz,ht,Limits.horizontal]

#print axioms hmon_rec
#print axioms hmon_low
end
end Harborth.Even47.Ordered
