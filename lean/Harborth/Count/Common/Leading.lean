import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field
import Harborth.Count.Common.Path
import Harborth.Tools.Split

/-!
# The count: common tools for one grid: Leading
Paper: Section `sec:count`.
Parts: Rank, Field, Leading, LeadingTests, Domain, Isotropic, MixedTests, StripTest. Last result:
`via_free`.
-/

/-! ### Rank -/
section
namespace Harborth.Common
open Matrix Module LinearMap
variable {I J R k L : Type} [Fintype I] [Fintype J] [CommRing R] [Field k] [Field L]

theorem specialize_rank (incl : R →+* k) (hincl : Function.Injective incl)
    (ev : R →+* L) (M : Matrix I J R) :
    (M.map ev).rank ≤ (M.map incl).rank :=
  Splitting.Marked.specialize incl hincl ev M

theorem extend_rank (incl : k →+* L) (M : Matrix I J k) :
    (M.map incl).rank = M.rank := by
  apply le_antisymm
  · simpa using specialize_rank (RingHom.id k) Function.injective_id incl M
  · simpa using specialize_rank incl incl.injective (RingHom.id k) M

theorem extend_nullity (incl : k →+* L) (M : Matrix I J k) :
    finrank L (ker (M.map incl).mulVecLin) = finrank k (ker M.mulVecLin) := by
  have h := (M.map incl).mulVecLin.finrank_range_add_finrank_ker
  have g := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h g
  change (M.map incl).rank + _ = _ at h
  change M.rank + _ = _ at g
  rw [extend_rank] at h
  exact Nat.add_left_cancel (h.trans g.symm)

end Harborth.Common
end

/-! ### Field -/
section
namespace Harborth.Common
open Harborth.Lists.OrderOne.Shift
noncomputable section
variable {a d : ℕ}
set_option maxHeartbeats 1200000

theorem independent_nodes (a d : ℕ) :
    AlgebraicIndependent F (node (a:=a) (d:=d)) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (T a d ⊕ T a d) F) (K a d)
  rw [show node (a:=a) (d:=d) = φ ∘ MvPolynomial.X from rfl]
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  exact (MvPolynomial.algebraicIndependent_X _ _).map' inj

end
end Harborth.Common
end

/-! ### Leading -/
section
namespace Harborth.Common.Limits
open Harborth.Lists.OrderOne.Shift Polynomial Finset
noncomputable section
variable {k I : Type} [Field k]

/-- Specialization of a rational function at zero, with an explicit regular representative. -/
def Red (f : Fr k) (x : k) : Prop :=
  ∃ p q : k[X], q.eval 0 ≠ 0 ∧ inc p = f * inc q ∧ p.eval 0 = x * q.eval 0

namespace Red
variable {f g : Fr k} {x y : k}

theorem poly (p : k[X]) : Red (inc p) (p.eval 0) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem const (x : k) : Red (algebraMap k (Fr k) x) x := by
  change Red (inc (C x)) x
  simpa using poly (C x)

theorem zero : Red (0 : Fr k) 0 := by simpa using const (0 : k)
theorem one : Red (1 : Fr k) 1 := by simpa using const (1 : k)

theorem eq_zero (h : Red f x) (e : f = 0) : x = 0 := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  rw [e,zero_mul] at hp
  have hz : p = 0 := inc_inj (hp.trans (map_zero _).symm)
  rw [hz,eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hq

theorem ne_zero (h : Red f x) (hx : x ≠ 0) : f ≠ 0 := fun e => hx (h.eq_zero e)

theorem mul (h : Red f x) (l : Red g y) : Red (f*g) (x*y) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨u,v,hv,hu,hw⟩ := l
  exact ⟨p*u,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv,
    by rw [map_mul,map_mul,hp,hu]; ring, by rw [eval_mul,eval_mul,he,hw]; ring⟩

theorem add (h : Red f x) (l : Red g y) : Red (f+g) (x+y) := by
  obtain ⟨p,q,hq,hp,he⟩ := h
  obtain ⟨u,v,hv,hu,hw⟩ := l
  exact ⟨p*v+u*q,q*v,by rw [eval_mul]; exact mul_ne_zero hq hv,
    by simp only [map_add,map_mul,hp,hu]; ring, by simp only [eval_add,eval_mul,he,hw]; ring⟩

theorem inv (h : Red f x) (hx : x ≠ 0) : Red f⁻¹ x⁻¹ := by
  have hf := h.ne_zero hx
  obtain ⟨p,q,hq,hp,he⟩ := h
  exact ⟨q,p,by rw [he]; exact mul_ne_zero hx hq,
    by rw [hp, inv_mul_cancel_left₀ hf],by rw [he,inv_mul_cancel_left₀ hx]⟩

theorem pow (h : Red f x) (n : ℕ) : Red (f^n) (x^n) := by
  induction n with
  | zero => simpa using (one (k:=k))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {s : Finset I} {f : I → Fr k} {x : I → k} (h : ∀ i ∈ s, Red (f i) (x i)) :
    Red (∑ i ∈ s, f i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (k:=k))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {s : Finset I} {f : I → Fr k} {x : I → k} (h : ∀ i ∈ s, Red (f i) (x i)) :
    Red (∏ i ∈ s, f i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (k:=k))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Red

theorem erase_cond [DecidableEq I] [Fintype I] (f : I → k) (i : I) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← prod_erase univ (f:=fun j => if j = i then 1 else f j) (a:=i) (by simp)]
  exact prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm

variable {a d : ℕ}
def eps (k : Type) [Field k] := inc (X : k[X])
def uProd (a d : ℕ) : K a d := ∏ i : A d, u i

theorem eps_ne : eps k ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr X_ne_zero

theorem eps_red : Red (eps k) 0 := by simpa [eps] using Red.poly (X : k[X])

theorem u_ne (i : A d) : u (a:=a) i ≠ 0 := (independent_nodes a d).ne_zero _

theorem uProd_ne : uProd a d ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => u_ne _

theorem reciprocal_weight (i : A d) :
    (∏ _ : A a, ((u (a:=a) i)⁻¹ + 0)⁻¹) *
    (∏ q ∈ univ.erase i, ((u (a:=a) i)⁻¹ + (u q)⁻¹)⁻¹) =
    weight u i * (u i)^(2*(a+d)-2) * uProd a d := by
  have h (q : A d) : ((u (a:=a) i)⁻¹ + (u q)⁻¹)⁻¹ =
      (u i + u q)⁻¹ * u i * u q := by
    rw [show (u (a:=a) i)⁻¹ + (u q)⁻¹ = (u i + u q) / (u i * u q) by
      field_simp [u_ne]; ring, inv_div, div_eq_mul_inv]; ring
  have hd : 0 < d := by have := i.isLt; omega
  simp only [add_zero,inv_inv,h,prod_mul_distrib,prod_const,card_univ,card_erase_of_mem,
    mem_univ, A,Fintype.card_fin,weight]
  unfold uProd
  rw [← prod_erase_mul univ (u (a:=a)) (mem_univ i)]
  have e : u (a:=a) i ^ (2*a) * u i ^ (2*d-1) = u i ^ (2*(a+d)-2) * u i := by
    rw [← pow_add,show 2*a+(2*d-1) = (2*(a+d)-2)+1 by omega,pow_succ]
  rw [← mul_assoc,mul_left_comm, e]; ring

end
end Harborth.Common.Limits
end

/-! ### LeadingTests -/
section
namespace Harborth.Common.Limits
open Finset Harborth.Common.Cube LinearMap
noncomputable section
variable {a d j : ℕ} {D : B1 a d}

def horizontal (D : B1 a d) (f : A a → A d → A a → K a d) : K a d :=
  ∑ p, ∑ r, ∑ q, weight (s (d:=d)) p * weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inr (.inl p)) (.inl (r,q))) * f p q r

def vertical (D : B1 a d) (f : A d → A d → A a → K a d) : K a d :=
  ∑ i, ∑ r, ∑ q, weight (u (a:=a)) i * weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inr (.inr i)) (.inl (r,q))) * f i q r

end
end Harborth.Common.Limits
end

/-! ### Domain -/
section
namespace Harborth.Common.Ordered
open Harborth.Common.Cube Limits Finset Module LinearMap
noncomputable section
variable {a d : ℕ}

abbrev Level (a d : ℕ) := ↥(Icc 1 (min a d - 1))

end
end Harborth.Common.Ordered
end

/-! ### Isotropic -/
section
namespace Harborth.Common.Ordered
open Finset Module LinearMap Harborth.Detectors
noncomputable section
variable {a d : ℕ} {k I : Type} [Field k] [Fintype I]

abbrev Pair (a d : ℕ) := (A a × A d) × (A a × A d)
def crossings (D : B1 a d) := univ.filter fun z : Pair a d =>
  z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ D.R (.inl z.1) (.inl z.2) = 1

def scale (z : Pair a d) : K a d :=
  weight s z.1.1 * weight s z.2.1 * weight u z.1.2 * weight u z.2.2 *
    (s z.1.1 + s z.2.1) * (u z.1.2 + u z.2.2)

theorem weight_nonzero [CharP k 2] [DecidableEq I] {x : I → k}
    (hx : Function.Injective x) (i : I) : weight x i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  apply inv_ne_zero
  rw [Ne,CharTwo.add_eq_zero]
  exact fun e => (mem_erase.mp hj).1 (hx e).symm

theorem scale_nonzero (D : B1 a d) (z : ↥(crossings D)) : scale z.val ≠ 0 := by
  obtain ⟨h,g,_⟩ := (mem_filter.mp z.property).2
  have hs : Function.Injective (s (a:=a) (d:=d)) := fun _ _ e =>
    Sum.inl.inj (Sum.inl.inj ((independent_nodes a d).injective e))
  have hu : Function.Injective (u (a:=a) (d:=d)) := fun _ _ e =>
    Sum.inr.inj (Sum.inl.inj ((independent_nodes a d).injective e))
  unfold scale
  simp only [ne_eq,mul_eq_zero,weight_nonzero hs,weight_nonzero hu,CharTwo.add_eq_zero,
    hs.eq_iff,hu.eq_iff,ne_of_lt h,g,false_or,not_false_eq_true]

abbrev Values (D : B1 a d) := (↥(crossings D) → K a d) × (↥(crossings D) → K a d)
def pairing (D : B1 a d) : Values D →ₗ[K a d] Values D →ₗ[K a d] K a d :=
  LinearMap.mk₂ _ (fun f g => ∑ z : ↥(crossings D), scale z.val * (f.1 z * g.2 z + f.2 z * g.1 z))
    (by intros; simp [add_mul,mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib]; ring)
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem nondegenerate (D : B1 a d) (f : Values D) (h : ∀ g, pairing D f g = 0) : f = 0 := by
  classical
  apply Prod.ext
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero D] using h (0,Pi.single z 1)
  · funext z
    simpa [pairing,Pi.single_apply,scale_nonzero D] using h (Pi.single z 1,0)

end
end Harborth.Common.Ordered
end

/-! ### MixedTests -/
section
namespace Harborth.Common.Ordered
open Harborth.Lists.OrderOne.Shift Finset Harborth.Common.Cube LinearMap Limits
noncomputable section
variable {a d j l α β c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

/-- R[J] in the slot order (u,s;v,Y). -/
def slotSum (D : B1 a d) (J : A d → A a → A d → A a → K a d) :=
  ∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
    weight (s (d:=d)) r * weight (u (a:=a)) q * Path.entry D p i r q * J i p q r

end
end Harborth.Common.Ordered
end

/-! ### StripTest -/
section
namespace Harborth.Common.Ordered
open Finset Harborth.Common.Cube Limits
noncomputable section
variable {a d c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 1200000

theorem s_injective : Function.Injective (s (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem u_injective : Function.Injective (u (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)

theorem free {k : Type} [Field k] [CharP k 2] {n m : ℕ} {x : A n → k}
    (hx : Function.Injective x) (h : m+2 ≤ 2*n) : ∑ i, weight x i * x i ^ m = 0 := by
  have hc : Fintype.card (A n) = 2*n := Fintype.card_fin _
  rw [power hx m (by omega),if_neg (by omega)]

def viaSum (D : B1 a d) (J : A d → A a → A d → A a → K a d) :=
  ∑ p, ∑ i, ∑ r, ∑ q, weight (s (d:=d)) p * weight (u (a:=a)) i *
    weight (s (d:=d)) r * weight (u (a:=a)) q * Path.via D p i r q * J i p q r

theorem via_free (D : B1 a d) (J : A d → A a → A d → A a → K a d) :
    viaSum D J =
    horizontal D (fun p q r => ∑ i, weight (u (a:=a)) i * J i p q r) +
    vertical D (fun i q r => ∑ p, weight (s (d:=d)) p * J i p q r) := by
  simp only [viaSum,Path.via,mul_add,add_mul,sum_add_distrib,horizontal,vertical,mul_sum]
  apply congrArg₂ (· + ·)
  · simp_rw [sum_comm (γ:=A d) (α:=A a)]
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro r _
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro q _
    ring
  · conv_lhs => rw [sum_comm]
    apply sum_congr rfl; intro i _
    conv_rhs =>
      arg 2; ext
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro q _
    ring

end
end Harborth.Common.Ordered
end
