import SevenFirstDivide
import SevenFirstMultiplier
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable [CharP K 2]
variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)
variable (A : Horiz K d) (r : Fin 7)
  (splitD : ∀ a i b j, D.lift a i b j = A a b j + D.matrix r i b j)
  (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v))
variable (keys : D.Keys 1 C)
variable (adj : Adjacency D.matrix)
  (tr : D.RowTrace (a:=3) adj (eval C))
  (F : Fin 7 → Tri K (2*d))
  (fac : ∀ a u v, eval C u (D.x a) v (D.x a) = (u+v) * Tri.value (F a) u v)
variable (mom : SevenMoment.Moments D.x D.u D.matrix r (topH C))
include splitD hd deg tr fac mom

lemma lift_strip :
    (∑ a, lagWt D.x a ^ 2 * probe (D.tournaments adj a) D.u (Tri.value (F a))
        (fun x y => x^(d-1)*pStrip C (D.x a) y)) =
    HH D A (fun s v => s * pStrip C s v ^ 2) := by
  have lhs (a) : (fun x y : K => x^(d-1)*pStrip C (D.x a) y) =
      ∑ z, C z • (fun x y => x^(d-1)*pTerm z (D.x a) y) := by
    funext x y
    simp only [pStrip,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have rhs : (fun s v => s * pStrip C s v ^ 2) =
      ∑ z, C z • (fun s v => s * pStrip C s v * pTerm z s v) := by
    funext s v
    rw [sq,← mul_assoc]
    conv_lhs => rhs; unfold pStrip
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [rhs]
  simp only [lhs,map_sum,map_smul,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z.val.2.1.val = d ∧ z.val.2.2.val ≤ 3
  · have cap := support z
    have he := z_eq D C adj tr F fac (d-1) z.val.1.1.val (z.val.2.2.val-1) 0
      (by omega) (by omega) (by omega) (by omega)
    rw [term_top D C A r splitD hd deg mom _ _ (by omega) (by omega)] at he
    simp only [pTerm,if_pos hz,← he,Z,Nat.add_zero,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have ep : (fun x y : K => x^(d-1) * (D.x a ^ (z.val.2.2.val-1) * y ^ z.val.1.1.val)) =
        D.x a ^ (z.val.2.2.val-1) • (fun x y : K => x^(d-1) * y ^ z.val.1.1.val) := by
      funext x y; simp only [Pi.smul_apply,smul_eq_mul]; ring
    rw [ep,map_smul,smul_eq_mul]
    change lagWt D.x a ^ 2 * (C z * (D.x a ^ (z.val.2.2.val-1) *
      response (D.tournaments adj a) D.u (Tri.value (F a)) (d-1) z.val.1.1.val)) = _
    ring
  · simp [pTerm,hz,probe,HH]

omit mom
include keys
lemma local_strip (a : Fin 7) (nx : D.x a ≠ 0)
    (Q : Tri K (2*d)) (w : Tri.Width (d-1) Q)
    (div : ∀ x y, Tri.value (F a) x y = (x+y) * Tri.value Q x y) :
    lagWt D.x a ^ 2 * (D.x a)⁻¹ *
      (∑ i, ∑ j, tourEntry (K:=K) ((D.tournaments adj a).adj i j) * lagWt D.u i * lagWt D.u j *
        D.u i * ((D.u i + D.u j) * Tri.value Q (D.u i) (D.u j)) ^ 2) =
    lagWt D.x a ^ 2 * probe (D.tournaments adj a) D.u (Tri.value (F a))
        (fun x y => x^(d-1)*pStrip C (D.x a) y) := by
  have eq : proj D.u (Tri.value Q) =
      D.x a • (fun x y : K => x^(d-1) * pStrip C (D.x a) y) := by
    funext x y
    have e := col_moment D C hd deg (d-1) (by omega) (D.x a) y (D.x a)
    simp only [fac,div,← mul_assoc (D.u _ + _),← sq,if_pos (show d-1+1=d by omega)] at e
    simp only [proj,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,e]
    ring
  have z := multiplier D.hu (D.tournaments adj a) (Tri.value (F a)) Q w
    (fun p q hp hq => rect_zero D C A r splitD hd deg keys adj tr F fac p q hp hq a)
  rw [eq,map_smul,smul_eq_mul] at z
  trans lagWt D.x a ^ 2 * (D.x a)⁻¹ * probe (D.tournaments adj a) D.u
    (Tri.value (F a)) (timesU (Tri.value Q))
  · congr 1
    simp only [probe,timesU,LinearMap.coe_mk,AddHom.coe_mk,CharTwo.sub_eq_add,div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [z]; field_simp


end
end Harborth.BasePaper.Spoke.Seven

