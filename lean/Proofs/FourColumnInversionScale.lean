import FourColumnInversionAPI
import FourColumnTri
namespace Harborth.BasePaper.Spoke.Four
open NoPole Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a h : ℕ}

def unitFactor (x s : Fr K) := 1 + δ K * x * s
def scaledSlot (p : I a h) (x s : Fr K) :=
  x ^ expU p * s ^ hor p * unitFactor x s ^ col p

def normal (p : I a h) (K : Type) [Field K] := δ K ^ hor p / δ K ^ p.j

lemma normal_ne (p : I a h) : normal p K ≠ 0 :=
  div_ne_zero (pow_ne_zero _ δ_ne) (pow_ne_zero _ δ_ne)

lemma slot_eq (p : I a h) (x s : Fr K) (hx : x ≠ 0) :
    normal p K * scaledSlot p x s = x^2 * tilt p (δ K * x)⁻¹ s := by
  have e : expU p + p.j = 2 + hor p := by
    have := p.hk
    have := p.hj
    unfold expU hor col
    omega
  have hd : δ K ≠ 0 := δ_ne
  have f : s/(δ K*x)⁻¹ = δ K*x*s := by rw [div_inv_eq_mul,mul_comm]
  rw [normal,scaledSlot,tilt,f,unitFactor,inv_pow,mul_pow,mul_pow,mul_pow]
  field_simp
  have eq : x^expU p * x^p.j = x^2 * x^hor p := by rw [← pow_add,e,pow_add]
  grind

def run (B : I a h → I a h → K[X]) (x s v y : Fr K) :=
  ∑ p, ∑ q, inc K (B p q) * scaledSlot p x s * scaledSlot q v y

def low (B : I a h → I a h → K[X]) := fun p q => (B p q).eval 0

structure Regular (A : I a h → I a h → Fr K) (B : I a h → I a h → K[X]) (c : Fr K) : Prop where
  scalar : c ≠ 0
  ne : low B ≠ 0
  sy : ∀ p q, B p q = B q p
  sp : ∀ p q, B p q ≠ 0 → 2*h+1 ≤ p.k+q.k
  exactEq : ∀ x s v y, x ≠ 0 → v ≠ 0 → run B x s v y =
    c * x^2 * v^2 * raw A (δ K * x)⁻¹ s (δ K * v)⁻¹ y

theorem regularize [CharP (Fr K) 2] (A : I a h → I a h → Fr K)
    (ne : A ≠ 0) (sp : Supported A) (sym : ∀ p q, A p q = A q p) :
    ∃ B c, Regular A B c := by
  obtain ⟨M,mne,msp,msy,eval⟩ := triangular A ne sp sym
  let W := fun p q => M p q * normal p K * normal q K
  have nz : W ≠ 0 := by
    intro z
    apply mne
    funext p q
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (congrFun (congrFun z p) q)).resolve_right
      (normal_ne q))).resolve_right (normal_ne p)
  obtain ⟨B,c,hc,e,p,q,hpq⟩ := Pencil.primitive_matrix W nz
  refine ⟨B,c,hc,?_,?_,?_,?_⟩
  · intro hz
    have ze := congrFun (congrFun hz p) q
    exact hpq (by simpa [low,coeff_zero_eq_eval_zero] using ze)
  · intro i j
    apply inc_inj
    change algebraMap K[X] (Fr K) _ = algebraMap K[X] (Fr K) _
    rw [e,e]
    unfold W
    rw [msy i j,mul_right_comm]
  · intro i j hne
    apply msp
    intro hz
    apply hne
    apply inc_inj
    rw [map_zero]
    exact (e i j).trans (by simp [W,hz])
  intro x s v y hx hv
  rw [run,raw,← eval,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show inc K (B i j) = _ from e i j]
  unfold W
  linear_combination (c*M i j*normal j K*scaledSlot j v y) * slot_eq i x s hx + (c*M i j*x^2*tilt i (δ K*x)⁻¹ s) * slot_eq j v y hv
end
end Harborth.BasePaper.Spoke.Four
