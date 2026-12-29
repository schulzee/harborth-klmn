import Even47KeysNext
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

/-- The coefficient of u^n, with the other three variables on the grid. -/
def band (Q : Slot a d) (n : ℕ) : Grid3 a d :=
  fun r b t => ∑ k, recover u n k * Q k r b t

def cmWt (a d p n : ℕ) : K a d :=
  ∑ k, weight (u (a:=a) (d:=d)) k * u k ^ (n+p)

theorem band_sum (q : Q ∈ spanOf (colCap d)) (p : ℕ) (r : A a) (b : A d) (t : A a) :
    cm Q p r b t = ∑ n ∈ range (2*d), cmWt a d p n * band Q n r b t := by
  induction q using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have lt : z.u < 2*d := by unfold colCap at hz;omega
    have ev (n : ℕ) : band (mono z : Slot a d) n r b t =
        (if n=z.u then 1 else 0) * s r ^ z.s * u b ^ z.v * s t ^ z.y := by
      rw [← recover_power (u_injective (a:=a) (d:=d)) n lt]
      simp only [band,mono,sum_mul,mul_assoc]
    rw [sum_eq_single_of_mem z.u (mem_range.mpr lt)]
    · rw [ev,if_pos rfl,one_mul]
      simp only [cmWt,cm,mono,sum_mul,pow_add]
      apply sum_congr rfl;intro k _;ring
    · intro n _ ne;rw [ev,if_neg ne];simp
  | zero => simp [cm,band]
  | add X Y _ _ hX hY =>
    simp only [cm,band,Pi.add_apply,mul_add,sum_add_distrib] at *
    rw [hX,hY]
  | smul x X _ hX =>
    have le : cm (x • X) p r b t = x * cm X p r b t := by
      simp only [cm,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intro k _;ring
    rw [le,hX,mul_sum]
    apply sum_congr rfl; intro n _
    simp only [band,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intro k _;ring

theorem ht_bands (D : B1 a d) (q : Q ∈ spanOf (colCap d)) (p e g h : ℕ) :
    hmon D (wSlot a d * Q) p e g h =
    ∑ n ∈ range (2*d), cmWt a d p n * ht D (band Q n) e g h := by
  rw [hmon_cm]
  simp only [ht,Limits.horizontal,band_sum q,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro r _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro t _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl; intro n _; ring

theorem ht_isolate (q : Q ∈ spanOf (colCap d)) (tests : HorizontalTests D (wSlot a d * Q)) :
    ∀ p e g h, p < d → e < a → g+p < 2*d → h+p < a+d →
      ht D (band Q (2*d-1-p)) e g h = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro e g h hp he hg hh
    have z := tests p e g h hp he hg hh
    rw [ht_bands D q,sum_eq_single_of_mem (2*d-1-p) (mem_range.mpr (by omega))] at z
    · have hc : Fintype.card (A d) = 2*d := Fintype.card_fin _
      have one : cmWt a d p (2*d-1-p) = 1 := by
        rw [cmWt,power u_injective _ (by omega),if_pos (by omega)]
      rwa [one,one_mul] at z
    · intro n hn ne
      rw [mem_range] at hn
      by_cases lo : n+p+2 ≤ 2*d
      · rw [cmWt,free u_injective lo,zero_mul]
      · have t := ih (2*d-1-n) (by omega) e g h (by omega) he (by omega) (by omega)
        rw [show 2*d-1-(2*d-1-n)=n by omega] at t
        rw [t,mul_zero]

theorem horizontal_band (sh : Shape i Q) (tests : HorizontalTests D (wSlot a d * Q))
    (hc : 0 < c) (cd : c ≤ d) (he : e < a) (hg : g < d+c) (hh : h < a+c) :
    ht D (band Q (d-1+c)) e g h = 0 := by
  have cap : Q ∈ spanOf (colCap d) := by
    refine Submodule.span_le.mpr ?_ sh.box
    rintro _ ⟨z,hz,rfl⟩;exact mon_mem _ hz.1
  rw [show d-1+c=2*d-1-(d-c) by omega]
  exact ht_isolate cap tests _ _ _ _ (by omega) he (by omega) (by omega)

#print axioms horizontal_band
end
end Harborth.Even47.Ordered
