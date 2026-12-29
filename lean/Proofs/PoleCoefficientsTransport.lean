import PoleCoefficientsPath
import EvenStageQuad

/-! The shift identity and column transport for the order-two system, §2.3 (8).
The path need not satisfy a crossing or tournament axiom. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d m n L : ℕ}

/-- Linear span of the first-slot box, with no cap on the second slot. -/
def Box (e f : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ i j g h, i ≤ f ∧ j ≤ e ∧ W = mono i j g h}

lemma low_box {J : Coeff K a d L} (h : Low J) :
    eval J ∈ Box a (d+L-1) := by
  have eq : eval J = ∑ z, J z • (mono z.val.1.1.val z.val.1.2.val z.val.2.1.val z.val.2.2.val -
      mono z.val.2.1.val z.val.2.2.val z.val.1.1.val z.val.1.2.val : Func K) := by
    funext u s v y
    simp only [eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mono,alt,term,mul_assoc]
  rw [eq]
  apply Submodule.sum_mem
  intro z _
  by_cases hz : J z = 0
  · rw [hz,zero_smul]; exact Submodule.zero_mem _
  obtain ⟨he,hh⟩ := h z hz
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · exact Submodule.subset_span ⟨_,_,_,_,by omega,he,rfl⟩
  · exact Submodule.subset_span ⟨_,_,_,_,by omega,hh,rfl⟩

variable (D : Data K m n)

def raw (p q k l : ℕ) : Func K →ₗ[K] K :=
  (D.quad D.lift).comp (LinearMap.mul K (Func K) (fun u s v y => (s-y) * mono p k q l u s v y))

lemma shift (Q : Func K) (p q k l : ℕ) :
    raw D (p+1) q k l Q - raw D p (q+1) k l Q =
      raw D p q k l (fun u s v y => (u-v)*Q u s v y) := by
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',← map_sub]
  congr 1
  funext u s v y
  simp only [Pi.sub_apply,Pi.mul_apply,mono,pow_succ]
  ring

lemma raw_key (J : Coeff K a d L) (p q k l : ℕ) :
    raw D p q k l (fun u s v y => (u-v)*eval J u s v y) = D.key J p q k l := by
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',Data.quad,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.mul_apply,mono,Data.key,moment,Data.strip,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma raw_small {B P : Pairing K m n} (hp : Path P) (hl : D.lift = lift B P)
    {Q : Func K} {e f p q k l : ℕ} (h : Q ∈ Box e f)
    (hc : p+f+2 ≤ n) (hr : k+e+3 ≤ m) : raw D p q k l Q = 0 := by
  suffices Box (K := K) e f ≤ LinearMap.ker (raw D p q k l) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,g,t,hi,hj,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  have eq : (fun u s v y : K => (s-y)*mono p k q l u s v y) * mono i j g t =
      mono (p+i) (k+j+1) (q+g) (l+t) - mono (p+i) (k+j) (q+g) (l+t+1) := by
    funext u s v y
    simp only [Pi.mul_apply,Pi.sub_apply,mono,pow_add,pow_one]; ring
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',eq,map_sub,hl,Data.quad_mono,
    Data.prodTest]
  rw [lift_left hp _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left hp _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),sub_zero]

variable (G : Data K (2*a+1) (2*d)) {B P : Pairing K (2*a+1) (2*d)}

def Tests (W : Func K) (b : ℕ) :=
  ∀ p q k l, p ≤ d → p+q < 2*d → k+2 ≤ a → l ≤ b → raw G p q k l W = 0

/-- Transport at the initial stage, for every first-column exponent p ≤ d.
In fact the second row exponent may reach a, two beyond (8). -/
theorem initial (hp : Path P) (hl : G.lift = lift B P)
    (hd : 3 ≤ d) {J : Coeff K a d L} (hL : L ≤ 2)
    (h : Low J) (keys : G.Keys 1 J) : Tests G (eval J) a := by
  intro p q k l hpd hq hk he
  induction p generalizing q with
  | zero => exact raw_small G hp hl (low_box h) (by omega) (by omega)
  | succ p ih =>
    by_cases hc : p+1+(d+L-1)+2 ≤ 2*d
    · exact raw_small G hp hl (low_box h) hc (by omega)
    have hz := shift G (eval J) p q k l
    rw [raw_key,keys (d-(p+1)) (by omega) p q k l (by omega) (by omega)
      (by omega) (by omega), ih (q+1) (by omega) (by omega), sub_zero] at hz
    exact hz

/-- A quotient with small first-slot degrees inherits the full triangle
of tests from its numerator. No expansion at infinity is necessary. -/
theorem inherit_tests (hp : Path P) (hl : G.lift = lift B P)
    {b : ℕ} {Q : Func K} (box : Q ∈ Box a (2*d-2)) (hd : 1 ≤ d)
    (h : Tests G (fun u s v y => (u-v)*Q u s v y) b) : Tests G Q b := by
  intro p q k l hpd hq hk he
  induction p generalizing q with
  | zero => exact raw_small G hp hl box (by omega) (by omega)
  | succ p ih =>
    have hz := shift G Q p q k l
    rw [h p q k l (by omega) (by omega) hk he, ih (q+1) (by omega) (by omega),sub_zero] at hz
    exact hz

theorem transport (hp : Path P) (hl : G.lift = lift B P) (hd : 1 ≤ d)
    (Q : ℕ → Func K) {b j : ℕ} (h : Tests G (Q 0) b)
    (div : ∀ i < j, Q i = fun u s v y => (u-v)*Q (i+1) u s v y)
    (box : ∀ i < j, Q (i+1) ∈ Box a (2*d-2)) :
    Tests G (Q j) b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    apply inherit_tests G hp hl (box j (by omega)) hd
    rw [← div j (by omega)]
    exact ih (fun i hi => div i (by omega)) (fun i hi => box i (by omega))

/-- Equation (8) with the stronger bound l ≤ a. -/
theorem order_two (hp : Path P) (hl : G.lift = lift B P) (hd : 3 ≤ d)
    {J : Coeff K a d 2} (h : Low J) (keys : G.Keys 1 J)
    (Q : ℕ → Func K) {j : ℕ} (start : Q 0 = eval J)
    (div : ∀ i < j, Q i = fun u s v y => (u-v)*Q (i+1) u s v y)
    (box : ∀ i < j, Q (i+1) ∈ Box a (2*d-2)) :
    Tests G (Q j) a := by
  apply transport G hp hl (by omega) Q _ div box
  rw [start]
  exact initial G hp hl hd le_rfl h keys

end
end Harborth.PoleCoefficients
