import Harborth.Count.Common.Path
import Harborth.Count.Common.Leading
import Harborth.OneGrid.OddSpace.LiftFrac
import Harborth.Count.Common.Slot
import Harborth.OneGrid.OddSpace.LiftBuild

/-!
# One grid: the first space for an even grid: Point
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: Partial, SpecialWeights, Collapse, Labels, Rect, Matrix, Full, Reduced, Weights, Mask, Value,
Raw, Point, Multiplier, Rational. Last result: `rational_zero`.
-/

/-! ### Partial -/
section
namespace Harborth.EvenGrid.Rational
open Common Finset Common.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

variable {Z : Type} [Field Z] [CharP Z 2] (Y : Fin b → Z) (z : Z)
lemma frac_sum (hy : Function.Injective Y) (nz : z ≠ 0)
    (sep : ∀ q, 1+z*Y q ≠ 0) (h : ℕ) (hh : h < b) :
    ∑ q, weight Y q * Y q ^ h * (1+z*Y q)⁻¹ =
    z ^ (b-1) * (z⁻¹) ^ h * ∏ q, (1+z*Y q)⁻¹ := by
  let W : Fin b ⊕ Unit → Z := Sum.elim Y (fun _ => z⁻¹)
  have eq (q) : z⁻¹ + Y q = (1 + z * Y q) / z := by field_simp
  have ne (q) : z⁻¹ ≠ Y q := fun e => sep q (by rw [← e,mul_inv_cancel₀ nz,CharTwo.add_self_eq_zero])
  have hw : Function.Injective W := by
    rintro (q|⟨⟩) (r|⟨⟩) e
    · exact congrArg _ (hy e)
    · exact False.elim (ne q e.symm)
    · exact False.elim (ne r e)
    · rfl
  have pw := Common.power hw h (by simp;omega)
  rw [if_neg (by simp;omega),Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)] at pw
  have wt (q) : weight W (.inl q) = weight Y q * (z * (1+z*Y q)⁻¹) := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,add_comm (Y q) z⁻¹,eq,div_eq_mul_inv]
  have wu : weight W (.inr default) = z ^ (b) * ∏ q, (1+z*Y q)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,eq,div_eq_mul_inv,prod_mul_distrib]
  apply mul_left_cancel₀ nz
  convert CharTwo.add_eq_zero.mp pw using 1
  · simp only [mul_sum,wt,W,Sum.elim_inl]
    apply sum_congr rfl; intros; ring
  rw [wu,show z^b=z^(b-1)*z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]];simp only [W,Sum.elim_inr];ring

end
end Harborth.EvenGrid.Rational
end

/-! ### SpecialWeights -/
section
namespace Harborth.EvenGrid.Rational
open Common Finset Common.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

section
variable {Z : Type} [Field Z] (X : Fin a → Z) (Y : Fin b → Z) (τ : Z)
def special : Fin a ⊕ Fin b → Z := Sum.elim (fun p => τ * X p) (fun q => (Y q)⁻¹)
lemma scaled_weight_left (nz : ∀ q, Y q ≠ 0) (nt : τ ≠ 0) (p : Fin a) :
    τ ^ (a-1) * weight (special X Y τ) (.inl p) =
    weight X p * (∏ q, Y q) * (∏ q, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inl p) =
      (∏ r ∈ univ.erase p, (τ*X p + τ*X r)⁻¹) * ∏ q, (τ*X p + (Y q)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have eq (q) : (τ*X p + (Y q)⁻¹)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show τ*X p+(Y q)⁻¹=(1+τ*X p*Y q)/Y q by field_simp [nz];ring,
      inv_div,div_eq_mul_inv]
  rw [spl,← mul_assoc,show τ ^(a-1) = ∏ _ ∈ univ.erase p, τ by simp,← prod_mul_distrib]
  have v (r) : τ * (τ*X p + τ*X r)⁻¹ = (X p + X r)⁻¹ := by
    rw [← mul_add,mul_inv,← mul_assoc,mul_inv_cancel₀ nt,one_mul]
  simp_rw [eq,v]
  rw [prod_mul_distrib,mul_assoc]
  rfl

lemma scaled_weight_right (ha : 0 < a) (nz : ∀ q, Y q ≠ 0) (q : Fin b) :
    weight (special X Y τ) (.inr q) =
    weight Y q * Y q ^ (a+b-2) * (∏ r, Y r) * (∏ p, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inr q) =
      (∏ p, ((Y q)⁻¹ + τ*X p)⁻¹) * ∏ r ∈ univ.erase q, ((Y q)⁻¹ + (Y r)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have e (p) : ((Y q)⁻¹ + τ*X p)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show (Y q)⁻¹+τ*X p=(1+τ*X p*Y q)/Y q by field_simp [nz],
      inv_div,div_eq_mul_inv]
  have h (r) : ((Y q)⁻¹ + (Y r)⁻¹)⁻¹ = (Y q + Y r)⁻¹ * Y q * Y r := by
    rw [show (Y q)⁻¹+(Y r)⁻¹=(Y q+Y r)/(Y q*Y r) by field_simp [nz];ring,
      inv_div,div_eq_mul_inv];ring
  rw [spl]
  simp only [e,h,prod_mul_distrib,prod_const,card_univ,card_erase_of_mem,mem_univ,
    Fintype.card_fin,weight]
  rw [← prod_erase_mul univ Y (mem_univ q)]
  have hq := q.isLt
  have eq : Y q ^ a * Y q ^ (b-1) = Y q ^ (a+b-2) * Y q := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [← mul_assoc,mul_left_comm,mul_right_comm (Y q ^ a),eq];ring
end

end
end Harborth.EvenGrid.Rational
end

/-! ### Collapse -/
section
namespace Harborth.EvenGrid.Rational
open Common Finset Common.Limits
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

variable {Z : Type} [Field Z] [CharP Z 2] (Y : A b → Z)
omit [CharP Z 2] in
lemma pow_left (τ X : Z) (nz : τ ≠ 0) (nx : X ≠ 0)
    (s t k h l : ℕ) (e : s+b-1 = t+k) (lt : l ≤ b) (hb : 0 < b) :
    (τ*X)^(2*b-1) * ((τ*X)⁻¹)^(t+l) * τ^s * X^(s+h) =
    (τ⁻¹)^h * (τ*X)^k * (τ*X)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(2*b-1+s+h) * X^(2*b-1+s+h) := by simp only [pow_add];ring
    _ = τ^(t+l+k+(b+h-l)) * X^(t+l+k+(b+h-l)) := by
      rw [show 2*b-1+s+h=t+l+k+(b+h-l) by omega]
    _ = _ := by simp only [pow_add];ring

omit [CharP Z 2] in
lemma pow_right (ha : 0 < a) (τ Y : Z) (nz : τ ≠ 0) (ny : Y ≠ 0)
    (s t k h l : ℕ) (e : s+b-1 = t+k) (lt : l ≤ b) (hb : 0 < b) :
    (τ*Y)^(2*a-1) * ((τ*Y)⁻¹)^(s+h) * τ^s * Y^(t+l) =
    τ^(2*a-1) * (τ⁻¹)^h * Y^(2*a+2*b-2) * (Y⁻¹)^k * (Y⁻¹)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(s+h) * Y^(2*a-1+(t+l)+k+(b+h-l)) := by simp only [pow_add];ring
    _ = τ^(s+h) * Y^(s+h+(2*a+2*b-2)) := by
      rw [show 2*a-1+(t+l)+k+(b+h-l)=s+h+(2*a+2*b-2) by omega]
    _ = _ := by simp only [pow_add];ring

theorem collapse (X : A a → Z) (τ : Z) (C : T a b → Z) (hx : Function.Injective X)
    (hy : Function.Injective Y) (nz : τ ≠ 0) (nx : ∀ p, X p ≠ 0) (ny : ∀ q, Y q ≠ 0)
    (sep : ∀ p q, 1+τ*X p*Y q ≠ 0) (s t k h l : ℕ)
    (e : s+b-1=t+k) (sa : s ≤ a) (tb : t < b) (ha : h < a) (lb : l ≤ b) :
    (∏ q, Y q) * (∑ p, ∑ q,
      weight X p * weight Y q * (C (.inl p) + C (.inr q)) *
      (τ^s * X p ^ (s+h) * Y q ^ (t+l)) * (1+τ*X p*Y q)⁻¹) =
    τ^(2*a-1) * (τ⁻¹)^h * (∑ i,
      C i * (weight (special X Y τ) i * special X Y τ i ^ (b+h-l) * special X Y τ i ^ k)) := by
  simp only [mul_add,add_mul,sum_add_distrib,Fintype.sum_sum_type]
  congr 1
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro p _
    have f := frac_sum Y (τ*X p) hy (mul_ne_zero nz (nx p)) (sep p) (t+l) (by omega)
    calc
      _ = weight X p * C (.inl p) * (∏ q, Y q) * τ^s * X p ^ (s+h) *
          (∑ q, weight Y q * Y q^(t+l) * (1+τ*X p*Y q)⁻¹) := by
        simp only [mul_sum];apply sum_congr rfl;intros;ring
      _ = (weight X p * (∏ q, Y q) * ∏ q, (1+τ*X p*Y q)⁻¹) * C (.inl p) *
          ((τ*X p)^(2*b-1)*((τ*X p)⁻¹)^(t+l)*τ^s*X p^(s+h)) := by rw [f];ring
      _ = _ := by
        rw [pow_left τ _ nz (nx p) s t k h l e lb (by omega),← scaled_weight_left X Y τ ny nz p]
        simp only [special,Sum.elim_inl];ring
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  have f := frac_sum X (τ*Y q) hx (mul_ne_zero nz (ny q))
    (fun p => by rw [mul_right_comm];exact sep p q) (s+h) (by omega)
  calc
    _ = weight Y q * C (.inr q) * (∏ q, Y q) * τ^s * Y q ^ (t+l) *
        (∑ p, weight X p * X p^(s+h) * (1+τ*Y q*X p)⁻¹) := by
      simp only [mul_sum];apply sum_congr rfl;intros;rw [mul_right_comm τ (Y q)];ring
    _ = weight Y q * (∏ q, Y q) * (∏ p, (1+τ*Y q*X p)⁻¹) * C (.inr q) *
        ((τ*Y q)^(2*a-1)*((τ*Y q)⁻¹)^(s+h)*τ^s*Y q^(t+l)) := by rw [f];ring
    _ = _ := by
      rw [pow_right (a:=a) (by omega) τ _ nz (ny q) s t k h l e lb (by omega),scaled_weight_right X Y τ (by omega) ny q]
      simp only [special,Sum.elim_inr,mul_right_comm τ (Y q)];ring

end
end Harborth.EvenGrid.Rational
end

/-! ### Labels -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev Ext (a d : ℕ) := Fr (K a d)
abbrev emb (a d : ℕ) : K a d →+* Ext a d := algebraMap _ _

def labA : T a d → Ext a d :=
  Sum.elim (fun p => eps (K a d) * emb a d (s p)) (fun q => (emb a d (u q))⁻¹)
def labB : T a d → Ext a d :=
  Sum.elim (fun p => (emb a d (s p))⁻¹) (fun q => eps (K a d) * emb a d (u q))

theorem s_ne (p : A a) : s (d:=d) p ≠ 0 := (independent_nodes a d).ne_zero _

theorem injA : Function.Injective (labA (a:=a) (d:=d)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (s_injective ((emb a d).injective (mul_left_cancel₀ (tau_ne _) h)))
  · exact (apart_eps (u_ne t) h).elim
  · exact (apart_eps (u_ne q) h.symm).elim
  exact congrArg Sum.inr (u_injective ((emb a d).injective (inv_injective h)))

theorem injB : Function.Injective (labB (a:=a) (d:=d)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (s_injective ((emb a d).injective (inv_injective h)))
  · exact (apart_eps (s_ne p) h.symm).elim
  · exact (apart_eps (s_ne r) h).elim
  exact congrArg Sum.inr (u_injective ((emb a d).injective (mul_left_cancel₀ (tau_ne _) h)))

abbrev Ring (a d : ℕ) := MvPolynomial (T a d ⊕ T a d) F
abbrev inclusion (a d : ℕ) : EvenGrid.Special.Ring a d →+* K a d := algebraMap _ _
theorem inject (a d : ℕ) : Function.Injective (inclusion a d) := IsFractionRing.injective _ _
variable (z : T a d → Ext a d)
def hom : EvenGrid.Special.Ring a d →+* Ext a d :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (fun i => emb a d (node (.inl i))) z)).toRingHom

theorem goodNode (p : T a d ⊕ T a d) :
    Good (inclusion a d) (EvenGrid.Special.hom z) (node p) (Sum.elim (fun i => emb a d (node (.inl i))) z p) := by
  have h := Good.image (inclusion a d) (EvenGrid.Special.hom z) (MvPolynomial.X p)
  unfold EvenGrid.Special.hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

end
end Harborth.EvenGrid.Special
end

/-! ### Rect -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

/-- Consecutive powers on an inverse-labelled rectangular grid.
A single argument also covers unequal axes. -/
theorem vanish_rect {Z : Type} [Field Z] {n m l : ℕ} {v : Fin n → Z}
    (hv : Function.Injective v) (nz : ∀ i, v i ≠ 0) (hm : 0 < m) (hl : 0 < l)
    (cap : n+1 ≤ m+l) (f : Fin n → Z)
    (h : ∀ i : Fin m, ∀ j : Fin l, ∑ p, v p ^ i.val * (v p)⁻¹ ^ j.val * f p = 0) :
    f = 0 := by
  have z : (fun p => (v p)⁻¹ ^ (l-1) * f p) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv
    intro e
    let i : Fin m := ⟨e.val-(l-1),by omega⟩
    let j : Fin l := ⟨(l-1)-e.val,by omega⟩
    have eq : e.val+j.val = i.val+(l-1) := by simp only [i,j]; omega
    rw [← h i j]
    apply sum_congr rfl
    intro p _
    rw [mul_comm _ (v p ^ e.val),← mul_assoc,inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
    apply congrArg (· * f p)
    rw [div_eq_div_iff (pow_ne_zero _ (nz p)) (pow_ne_zero _ (nz p)),← pow_add,← pow_add,eq]
  funext p
  exact (mul_eq_zero.mp (show (v p)⁻¹ ^ (l-1) * f p = 0 from congrFun z p)).resolve_left
    (pow_ne_zero _ (inv_ne_zero (nz p)))

end
end Harborth.EvenGrid.Special
end

/-! ### Matrix -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

variable (z : T a d → Ext a d)
def mat (D : B1 a d) (j : ℕ) : Matrix (Tests a d j) (Box a d j) (Ext a d) :=
  Matrix.of fun h i =>
    ∑ p : A a, ∑ q : A d, ∑ t : T a d,
      weight (emb a d ∘ s) p * weight (emb a d ∘ u) q * weight z t *
      emb a d (algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t))) *
      emb a d (s p) ^ (h.1.val + i.1.val) * emb a d (u q) ^ (h.2.1.val + i.2.1.val) *
      z t ^ (h.2.2.val + i.2.2.val)

/-- Each row imposes zero on one coefficient of the unassigned variable. -/
def eqA (j : ℕ) : Matrix (A a × Fin (d-j)) (Box a d j) (Ext a d) :=
  Matrix.of fun r i => if r.2 = i.2.1 then
    emb a d (s r.1) ^ i.1.val * z (.inl r.1) ^ i.2.2.val else 0

def eqB (j : ℕ) : Matrix (A d × Fin (a-j)) (Box a d j) (Ext a d) :=
  Matrix.of fun r i => if r.2 = i.1 then
    emb a d (u r.1) ^ i.2.1.val * z (.inr r.1) ^ i.2.2.val else 0

def rhsA' (j : ℕ) : Matrix (Tests a d j) (Fin (a+j) × A d) (Ext a d) :=
  Matrix.of fun h r => if h.1 = r.1 then
    emb a d (u r.2) ^ h.2.1.val * z (.inr r.2) ^ h.2.2.val else 0

def rhsB' (j : ℕ) : Matrix (Tests a d j) (Fin (d+j) × A a) (Ext a d) :=
  Matrix.of fun h r => if h.2.1 = r.1 then
    emb a d (s r.2) ^ h.1.val * z (.inl r.2) ^ h.2.2.val else 0

theorem gs (p : A a) : Good (inclusion a d) (EvenGrid.Special.hom z) (s p) (emb a d (s p)) :=
  goodNode z (.inl (.inl p))
theorem gu (q : A d) : Good (inclusion a d) (EvenGrid.Special.hom z) (u q) (emb a d (u q)) :=
  goodNode z (.inl (.inr q))
theorem gl (t : T a d) : Good (inclusion a d) (EvenGrid.Special.hom z) (lam t) (z t) :=
  goodNode z (.inr t)
theorem gf (x : F) : Good (inclusion a d) (EvenGrid.Special.hom z)
    (algebraMap F (K a d) x) (emb a d (algebraMap F (K a d) x)) := by
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) x with rfl|rfl
  · rw [map_zero,map_zero]; exact Good.zero
  rw [map_one,map_one]; exact Good.one

theorem gm (D : B1 a d) (hz : Function.Injective z) (h i) :
    Good (inclusion a d) (EvenGrid.Special.hom z) (moments D j h i) (mat z D j h i) := by
  simp only [moments,mat,of_apply]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun t => ?_
  have α := Good.weight (inject a d) (gs z) ((emb a d).injective.comp s_injective) p
  have β := Good.weight (inject a d) (gu z) ((emb a d).injective.comp u_injective) q
  have γ := Good.weight (inject a d) (gl z) hz t
  exact ((((((α.mul β).mul γ).mul (gf z _)).mul
    ((gs z _).pow _)).mul ((gu z _).pow _)).mul ((gl z _).pow _))

end
end Harborth.EvenGrid.Special
end

/-! ### Full -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

theorem fullA (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    Function.Injective (rhsA' (labA (a:=a) (d:=d)) j).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨r,p⟩
  exact congrFun (vanish_rect ((emb a d).injective.comp u_injective)
    (fun i => (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne i))
    (show 0 < d+j by omega) (show 0 < a+d by omega) (by omega)
    (fun i => f (r,i)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,rhsA',of_apply,Fintype.sum_prod_type,
        ite_mul,zero_mul,Pi.zero_apply] at z
      rw [sum_comm] at z
      simpa [labA] using z)) p

theorem fullB (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    Function.Injective (rhsB' (labB (a:=a) (d:=d)) j).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨r,p⟩
  exact congrFun (vanish_rect ((emb a d).injective.comp s_injective)
    (fun i => (map_ne_zero_iff _ (emb a d).injective).mpr (s_ne i))
    (show 0 < a+j by omega) (show 0 < a+d by omega) (by omega)
    (fun i => f (r,i)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,rhsB',of_apply,Fintype.sum_prod_type,
        ite_mul,zero_mul,Pi.zero_apply] at z
      rw [sum_comm] at z
      simpa [labB] using z)) p

end
end Harborth.EvenGrid.Special
end

/-! ### Reduced -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

def specA (D : B1 a d) (j : ℕ) :=
  OddGrid.coeffs (eqA labA j) (mat labA D j) (rhsA' labA j)
def specB (D : B1 a d) (j : ℕ) :=
  OddGrid.coeffs (eqB labB j) (mat labB D j) (rhsB' labB j)

def limA (D : B1 a d) (j : ℕ) := reduced a (fun i => i.2.2.val) (specA D j)
def limB (D : B1 a d) (j : ℕ) := reduced d (fun i => i.2.2.val) (specB D j)

theorem sizeA (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    finrank (K a d) (Common.spaceA D j) ≤ finrank (K a d) (EvenGrid.Special.limA D j) := by
  rw [EvenGrid.Special.limA,dim_reduced]
  unfold specA
  change finrank _ (OddGrid.coeffs (zeroA a d j) (moments D j) (rhsA a d j)) ≤ _
  refine Good.specialize (inject a d) ?_ (gm labA D injA) ?_ (EvenGrid.Special.fullA ha hd j)
  · intro p i
    simp only [zeroA,eqA,of_apply]
    split
    · exact ((gs labA _).pow _).mul ((gl labA _).pow _)
    exact Good.zero
  · intro p i
    simp only [rhsA,rhsA',of_apply]
    split
    · exact ((gu labA _).pow _).mul ((gl labA _).pow _)
    exact Good.zero

theorem sizeB (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    finrank (K a d) (Common.spaceB D j) ≤ finrank (K a d) (EvenGrid.Special.limB D j) := by
  rw [EvenGrid.Special.limB,dim_reduced]
  unfold specB
  change finrank _ (OddGrid.coeffs (zeroB a d j) (moments D j) (rhsB a d j)) ≤ _
  refine Good.specialize (inject a d) ?_ (gm labB D injB) ?_ (EvenGrid.Special.fullB ha hd j)
  · intro p i
    simp only [zeroB,eqB,of_apply]
    split
    · exact ((gu labB _).pow _).mul ((gl labB _).pow _)
    exact Good.zero
  · intro p i
    simp only [rhsB,rhsB',of_apply]
    split
    · exact ((gs labB _).pow _).mul ((gl labB _).pow _)
    exact Good.zero

theorem sized (D : B1 a d) (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    sigma D j ≤ finrank (K a d) (EvenGrid.Special.limA D j) + finrank (K a d) (EvenGrid.Special.limB D j) :=
  Nat.add_le_add (sizeA D ha hd j) (sizeB D ha hd j)

end
end Harborth.EvenGrid.Special
end

/-! ### Weights -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

theorem redA (p : A a) : Red (labA (a:=a) (d:=d) (.inl p)) 0 := by
  simpa only [labA,Sum.elim_inl,emb,zero_mul] using eps_red.mul (Red.const (s (d:=d) p))

theorem redB (q : A d) : Red (labA (a:=a) (d:=d) (.inr q)) (u q)⁻¹ :=
  (Red.const _).inv (u_ne _)

theorem leadA (p : A a) : Red (eps (K a d) ^ (2*a-1) * weight (labA (a:=a) (d:=d)) (.inl p))
    (weight s p * uProd a d) := by
  have eq : weight (labA (a:=a) (d:=d)) (.inl p) =
      (∏ r ∈ univ.erase p, (labA (a:=a) (d:=d) (.inl p) + labA (.inl r))⁻¹) *
      ∏ i : A d, (labA (.inl p) + labA (.inr i))⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp
  rw [eq,← mul_assoc,show eps (K a d) ^ (2*a-1) =
    ∏ _ ∈ univ.erase p, eps (K a d) by simp [A],← prod_mul_distrib]
  apply Red.mul
  · apply Red.prod
    intro r hr
    simp only [labA,Sum.elim_inl,← mul_add,mul_inv,← mul_assoc]
    rw [mul_inv_cancel₀ (tau_ne _),one_mul]
    apply ((Red.const _).add (Red.const _)).inv
    rw [Ne,CharTwo.add_eq_zero]
    exact fun e => (mem_erase.mp hr).1 (s_injective e.symm)
  · apply Red.prod
    intro i _
    simpa using ((redA (d:=d) p).add (redB (a:=a) i)).inv (by simpa using u_ne (a:=a) i)

theorem leadB (i : A d) : Red (weight (labA (a:=a) (d:=d)) (.inr i))
    (weight u i * (u i)^(2*(a+d)-2) * uProd a d) := by
  have eq : weight (labA (a:=a) (d:=d)) (.inr i) =
      (∏ p : A a, (labA (a:=a) (d:=d) (.inr i) + labA (.inl p))⁻¹) *
      ∏ q ∈ univ.erase i, (labA (.inr i) + labA (.inr q))⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp
  rw [eq,← reciprocal_weight]
  apply Red.mul
  · apply Red.prod
    intro p _
    exact ((redB i).add (redA p)).inv (by simp [u_ne])
  · apply Red.prod
    intro q hq
    apply ((redB _).add (redB _)).inv
    rw [Ne,CharTwo.add_eq_zero,_root_.inv_inj]
    exact fun e => (mem_erase.mp hq).1 (u_injective e.symm)

end
end Harborth.EvenGrid.Special
end

/-! ### Mask -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

/-- The four sums of (6.10), in source order x,y and target order s,t. -/
def support (a d : ℕ) (e : Powers) : Prop :=
  e.s+e.y+2 ≤ 2*a ∧ e.u+e.v+2 ≤ 2*d ∧
  e.s+e.v+3 ≤ a+d ∧ e.u+e.y+2 ≤ a+d

/-- Extend a vanishing test on two monomials to their spans. -/
theorem test {P Q : Powers → Prop}
    (m : Slot a d) (B : Slot a d →ₗ[K a d] K a d)
    (base : ∀ e, P e → ∀ f, Q f → B (m * mono e * rev (mono f)) = 0)
    (h : J ∈ spanOf P) (g : L ∈ spanOf Q) :
    B (m * J * rev L) = 0 := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    change B (m * mono e * flipMap a d L) = 0
    induction g using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f,hf,rfl⟩ := hw
      exact base e he f hf
    | zero => simp
    | add x y _ _ h g => rw [map_add,mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [map_smul,mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

def target (D : B1 a d) := (Common.Ordered.H D).comp (flipMap a d)

def defect (D : B1 a d) := R D - (Common.Ordered.H D + target D)

theorem shift_zero (D : B1 a d) {e f : Powers} (he : support a d e) (hf : support a d f)
    (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    defect D (mono (shiftP e f.flip i j)) = 0 := by
  apply sub_eq_zero.mpr
  apply mon_split
  apply threshold <;> unfold support at he hf <;> simp only [shiftP,Powers.flip] <;> omega

theorem mask (D : B1 a d) (h : J ∈ spanOf (support a d)) (g : L ∈ spanOf (support a d)) :
    R D (wz a d * J * rev L) = Common.Ordered.H D (wz a d * J * rev L) + target D (wz a d * J * rev L) := by
  apply sub_eq_zero.mp
  change defect D _ = 0
  refine test (wz a d) (defect D) ?_ h g
  intro e he f hf
  rw [rev_mono, four_terms,map_add,map_add,map_add]
  simp only [shift_zero D he hf 0 0 (by decide) (by decide),shift_zero D he hf 0 1 (by decide) (by decide),
    shift_zero D he hf 1 0 (by decide) (by decide),shift_zero D he hf 1 1 (by decide) (by decide),add_zero]

end
end Harborth.EvenGrid.Grid
end

/-! ### Value -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

abbrev Vec (a d j : ℕ) := Box a d j → Ext a d
abbrev Small (a d j : ℕ) := Box a d j → K a d

def value (f : Vec a d j) (p : A a) (q : A d) (t : T a d) :=
  ∑ i, f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val * labA t ^ i.2.2.val

def Normal (f : Vec a d j) (v : Small a d j) :=
  ∀ i, Red (eps (K a d) ^ min i.2.2.val a * f i) (v i)

variable {f : Vec a d j} {v : Small a d j}

theorem representative (D : B1 a d) (hv : v ∈ EvenGrid.Special.limA D j) :
    ∃ f ∈ specA D j, EvenGrid.Special.Normal f v := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := hv
  refine ⟨f,hf,?_⟩
  intro i
  have e : eps (K a d) ^ min i.2.2.val a * f i = inc (g i) := congrFun eq i
  rw [e,← c i]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using Red.poly (g i)

def lead (v : Small a d j) : Slot a d :=
  ∑ i, if i.2.2.val ≤ a then v i • mono ⟨i.2.1.val,i.1.val,0,i.2.2.val⟩ else 0

def wide (v : Small a d j) : Slot a d :=
  ∑ i, if a ≤ i.2.2.val then v i • mono ⟨i.2.1.val,i.1.val,a+d-1-i.2.2.val,0⟩ else 0

theorem vanish (hf : f ∈ ker (eqA labA j).mulVecLin) (p : A a) (q : A d) :
    EvenGrid.Special.value f p q (.inl p) = 0 := by
  let U := (eqA labA j).mulVecLin f
  have hU : U = 0 := hf
  have e : EvenGrid.Special.value f p q (.inl p) =
      ∑ r : Fin (d-j), emb a d (u q) ^ r.val * U (p,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,eqA,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold EvenGrid.Special.value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

end
end Harborth.EvenGrid.Special
end

/-! ### Raw -/
section
namespace Harborth.EvenGrid.Special
open Common Finset Matrix Module LinearMap Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift
open Harborth.OddGrid.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

def base (D : B1 a d) (t : T a d) (p : A a) (q : A d) (e g : ℕ) :=
  weight s p * weight u q * algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t)) * s p ^ e * u q ^ g

def raw (D : B1 a d) (f : Vec a d j) (e g h : ℕ) :=
  ∑ p : A a, ∑ q : A d, ∑ t : T a d, emb a d (EvenGrid.Special.base D t p q e g) *
    (weight labA t * labA t ^ h * EvenGrid.Special.value f p q t)

theorem raw_eval (D : B1 a d) (f : Vec a d j)
    (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)) :
    (mat labA D j).mulVecLin f (e,g,h) = EvenGrid.Special.raw D f e.val g.val h.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,mat,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  simp only [EvenGrid.Special.base,EvenGrid.Special.value,mul_sum,pow_add,weight,map_mul,map_pow,map_prod,map_inv₀,map_add,
    Function.comp_apply]
  apply sum_congr rfl;intro i _
  ring

theorem raw_rhs {D : B1 a d} {f : Vec a d j} (hf : f ∈ specA D j) :
    ∃ c : Fin (a+j) × A d → Ext a d,
      ∀ (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)),
      EvenGrid.Special.raw D f e.val g.val h.val =
      ∑ t : A d, emb a d (u t) ^ g.val * (emb a d (u t))⁻¹ ^ h.val * c (e,t) := by
  obtain ⟨c,k⟩ := hf.2
  refine ⟨c,?_⟩
  intro e g h
  rw [← EvenGrid.Special.raw_eval]
  have l := congrFun k (e,g,h)
  change _ = (mat labA D j).mulVecLin f (e,g,h) at l
  rw [← l]
  simp only [mulVecLin_apply,mulVec,dotProduct,rhsA',of_apply,Fintype.sum_prod_type,ite_mul,zero_mul]
  rw [sum_comm]
  simp [labA]

end
end Harborth.EvenGrid.Special
end

/-! ### Point -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

abbrev Coeff (a d j : ℕ) := Box a d j → Polynomial (K a d)
abbrev Tab (a d : ℕ) := A d → A a → A d → A a → Polynomial (K a d)

def sh (i : Box a d j) : Path.Powers :=
  ⟨i.2.1.val,i.1.val,d-1-(i.2.2.val-a),min i.2.2.val a⟩

def Normalized (f : Vec a d j) (P : EvenGrid.Positive.Coeff a d j) :=
  ∀ i, inc (P i) = eps (K a d) ^ min i.2.2.val a * f i

def numerator (P : EvenGrid.Positive.Coeff a d j) : Tab a d := fun q p t r =>
  ∑ i, P i * Polynomial.C (mono (sh i) q p t r)

def bit (D : B1 a d) (p : A a) (q : A d) (t : T a d) :=
  algebraMap F (K a d) (D.R (.inl (p,q)) (.inr t))

def w (D : B1 a d) (p : A a) (q : A d) (r : A a) (t : A d) :=
  weight s p * weight u q * (weight s r * weight u t) *
    (bit D p q (.inl r)+bit D p q (.inr t))

def rational (D : B1 a d) (R : Tab a d) (L : Slot a d) :=
  ∑ p, ∑ q, ∑ r, ∑ t, emb a d (w D p q r t * L q p t r) *
    inc (R q p t r) * (1 + eps (K a d) * emb a d (s r) * emb a d (u t))⁻¹

lemma sep (x y : K a d) (hy : y ≠ 0) :
    1 + eps (K a d) * emb a d x * emb a d y ≠ 0 := by
  intro e
  have h := (CharTwo.add_eq_zero.mp e).symm
  apply apart_eps hy (x:=x)
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (emb a d).injective).mpr hy)
  rwa [inv_mul_cancel₀ ((map_ne_zero_iff _ (emb a d).injective).mpr hy)]

lemma inc_emb (x : K a d) : inc (Polynomial.C x) = emb a d x := rfl
variable {P : EvenGrid.Positive.Coeff a d j} {f : Vec a d j} (D : B1 a d)

theorem point (hn : EvenGrid.Positive.Normalized f P) (e : Path.Powers) (ha : e.y < a) (hd : e.v ≤ d)
    (p : A a) (q : A d) (i : Box a d j) :
    (∏ t : A d, emb a d (u t)) * (∑ r : A a, ∑ t : A d,
      emb a d (w D p q r t * mono e q p t r) *
      inc (P i * Polynomial.C (mono (sh i) q p t r)) *
      (1 + eps (K a d) * emb a d (s r) * emb a d (u t))⁻¹) =
    eps (K a d) ^ (2*a-1) * (eps (K a d))⁻¹ ^ e.y * (∑ r : T a d, emb a d (EvenGrid.Special.base D r p q e.s e.u) *
      (weight labA r * labA r ^ (d+e.y-e.v) *
        (f i * emb a d (s p) ^ i.1.val * emb a d (u q) ^ i.2.1.val * labA r ^ i.2.2.val))) := by
  let C : T a d → Ext a d := fun r => emb a d (bit D p q r)
  let G := emb a d (weight s p * weight u q * s p ^ e.s * u q ^ e.u * s p ^ i.1.val * u q ^ i.2.1.val) * f i
  have z := congrArg (G * ·) (Rational.collapse (emb a d ∘ u) (emb a d ∘ s) (eps (K a d)) C
    ((emb a d).injective.comp s_injective) ((emb a d).injective.comp u_injective) (tau_ne _)
    (fun p => (map_ne_zero_iff _ (emb a d).injective).mpr (s_ne p))
    (fun q => (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne q))
    (fun p q => EvenGrid.Positive.sep _ _ (u_ne q))
    (min i.2.2.val a) (d-1-(i.2.2.val-a)) i.2.2.val e.y e.v
    (by have := q.isLt;omega) (by omega) (by have := q.isLt;omega) ha hd)
  convert z using 1
  · simp only [mul_sum]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro t _
    simp only [w,mono,sh,map_mul,EvenGrid.Positive.inc_emb,hn i,map_add,map_pow,G,C,weight,
      map_prod,map_inv₀,Function.comp_apply,pow_add]
    ring
  simp only [mul_sum]
  apply sum_congr rfl;intro r _
  change _ = G * (_ * (C r * (weight labA r * labA r ^ _ * labA r ^ _)))
  simp only [G,C,bit,Special.base,map_mul,map_pow]
  ring

end
end Harborth.EvenGrid.Positive
end

/-! ### Multiplier -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Matrix
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
theorem reduce (hn : Normalized f P) (D : B1 a d)
    (e : Path.Powers) (ha : e.y < a) (hd : e.v ≤ d) :
    (∏ t : A d, emb a d (u t)) * rational D (numerator P) (mono e) =
    eps (K a d) ^ (2*a-1) * (eps (K a d))⁻¹ ^ e.y * raw D f e.s e.u (d+e.y-e.v) := by
  simp only [rational,Special.raw,numerator,Special.value,map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Box a d j)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using point D hn e ha hd p q i

theorem dual {m : ℕ} {Z : Type} [Field Z] {u : A a → Z} (hu : Function.Injective u)
    (h : m ≤ 2*a) (d : Fin m → Z) :
    ∃ c : A a → Z, ∀ i : Fin m, d i = ∑ p, u p ^ i.val * c p := by
  let D : Matrix (A a) (A a) Z := Matrix.of fun i p => u p ^ i.val
  have inj : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  let e : A a → Z := fun i => if hi : i.val < m then d ⟨i.val,hi⟩ else 0
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj e
  refine ⟨c,fun i => ?_⟩
  have he : d i = e ⟨i.val,by omega⟩ := by simp [e]
  rw [he,← hc]
  rfl

theorem mulA (hf : f ∈ specA D j) (hj : j ≤ a) :
    ∃ c : A d → A a → Ext a d, ∀ (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)),
      raw D f e.val g.val h.val =
      ∑ q : A d, emb a d (u q) ^ g.val * (emb a d (u q))⁻¹ ^ h.val *
        ∑ p : A a, emb a d (s p) ^ e.val * c q p := by
  obtain ⟨w,hw⟩ := raw_rhs hf
  choose c hc using fun q : A d => dual ((emb a d).injective.comp s_injective)
    (m:=a+j) (by omega) (fun i => w (i,q))
  refine ⟨c,?_⟩
  intro e g h
  rw [hw]
  apply sum_congr rfl; intro q _
  rw [hc q e];rfl

end
end Harborth.EvenGrid.Positive
end

/-! ### Rational -/
section
namespace Harborth.EvenGrid.Positive
open Common Finset Common.Limits Common.Ordered
open Harborth.Lists.OrderOne.Shift Harborth.EvenGrid.Special
open Harborth.OddGrid.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
def box (a d j : ℕ) (e : Path.Powers) : Prop :=
  e.s < a+j ∧ e.u < d+j ∧ e.y < a ∧ e.v ≤ d

theorem rational_zero (hn : Normalized f P) (hf : f ∈ specA D j) (hj : j ≤ a)
    (L : Slot a d) (hL : L ∈ spanOf (box a d j)) (hd : ∀ p q r, L q p q r = 0) :
    rational D (numerator P) L = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose W hw using fun q : A d => dual ((emb a d).injective.comp s_injective)
    (m:=a) (by omega) (fun i => (eps (K a d) * emb a d (u q))⁻¹ ^ i.val)
  let R := ∏ t : A d, emb a d (u t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne t)
  suffices he : R * rational D (numerator P) L =
      eps (K a d) ^ (2*a-1) * ∑ q, ∑ p, ∑ r,
        emb a d (L q p q r) * c q p * W q r * (emb a d (u q))⁻¹ ^ d by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd]
  clear hd
  induction hL using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [reduce hn D e ha db,hc ⟨e.s,he⟩ ⟨e.u,hg⟩ ⟨d+e.y-e.v,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (eps (K a d) * emb a d (u q))⁻¹ ^ e.y =
        ∑ r : A a, emb a d (s r) ^ e.y * W q r := hw q ⟨e.y,ha⟩
    simp only [mono,map_mul,map_pow]
    calc
      _ = eps (K a d) ^ (2*a-1) * emb a d (s p) ^ e.s * emb a d (u q) ^ e.u * c q p *
          ((eps (K a d))⁻¹ ^ e.y * (emb a d (u q))⁻¹ ^ (d+e.y-e.v)) := by ring
      _ = _ := by
        rw [OddGrid.Slot.Lim.pow_adjust _ _ ((map_ne_zero_iff _ (emb a d).injective).mpr (u_ne q))
          e.y e.v db,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey =>
    simp only [rational,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib] at *
    rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a d r * ·) ex using 1 <;>
      simp only [rational,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring

end
end Harborth.EvenGrid.Positive
end
