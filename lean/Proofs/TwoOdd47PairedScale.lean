import TwoOdd47PairedSystem
/-! Scale x by ε and y by ε⁻¹. Both couplings acquire the same factor ε. -/
namespace Harborth.TwoOdd47.Paired
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.ThreeOdd47.Slot.Lim
open Harborth.Even47 (weight F)
open Harborth.BasePaper.Pencil (starC)
open Harborth.Even47.Limits Harborth.EvenStage.OrderOne.Shift

abbrev t (a b : ℕ) := eps (K a b)
def specialize (a b : ℕ) : Slot.Lim.Ring a b →+* Ext a b :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (Sum.elim
    (fun p => t a b * emb a b (x p)) (fun q => (t a b)⁻¹ * emb a b (y q)))
    (fun r => emb a b (lam r)))).toRingHom

abbrev Rel (u : K a b) (v : Ext a b) := Good (incR a b) (specialize a b) u v
lemma rx (p : O a) : Rel (x p) (t a b * emb a b (x p)) := by
  have h := Good.image (incR a b) (specialize a b) (MvPolynomial.X (.inl (.inl p)))
  unfold specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma ry (q : O b) : Rel (y q) ((t a b)⁻¹ * emb a b (y q)) := by
  have h := Good.image (incR a b) (specialize a b) (MvPolynomial.X (.inl (.inr q)))
  unfold specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma rl (r : T a b) : Rel (lam r) (emb a b (lam r)) := by
  have h := Good.image (incR a b) (specialize a b) (MvPolynomial.X (.inr r))
  unfold specialize at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h
lemma ryi (q : O b) : Rel (y q)⁻¹ (t a b * emb a b (y q)⁻¹) := by
  have h := (ry (a:=a) q).inv (incR_inj a b) (mul_ne_zero (inv_ne_zero (tau_ne _))
    ((map_ne_zero_iff _ (emb a b).injective).mpr (y_ne _)))
  rw [mul_inv,inv_inv] at h
  rw [map_inv₀]; exact h

lemma rwgt {I : Type} [Fintype I] [DecidableEq I] {z : I → K a b}
    (hz : Function.Injective z) {s : Ext a b} (hs : s ≠ 0)
    (h : ∀ i, Rel (z i) (s * emb a b (z i))) (i : I) :
    Rel (weight z i) ((s⁻¹)^(Fintype.card I - 1) * emb a b (weight z i)) := by
  have w := Good.weight (incR_inj a b) h
    (fun i j e => hz ((emb a b).injective (mul_left_cancel₀ hs e))) i
  simpa [weight,← mul_add,mul_inv,prod_mul_distrib,mul_comm] using w

def deg (a b : ℕ) {k : ℕ} (i : Box l m k) :=
  t a b ^ i.1.val * (t a b)⁻¹ ^ i.2.1.val
def wt (a b : ℕ) := (t a b)⁻¹ ^ (2*a) * t a b ^ (2*b)
lemma rtest (G : B1 a b n) (v : Fin n) (i : Box L N (a+b+1)) (u : Box l m (a+b+1)) :
    Rel (test G v l m L N i u) (wt a b * deg a b i * deg a b u * emb a b (test G v l m L N i u)) := by
  have wx := rwgt xin (tau_ne _) (rx (a:=a) (b:=b))
  have wy := rwgt yin (inv_ne_zero (tau_ne _)) (ry (a:=a) (b:=b))
  simp only [O,Fintype.card_fin,Nat.add_sub_cancel,inv_inv] at wx wy
  have wl (r : T a b) : Rel (weight lam r) (emb a b (weight lam r)) := by
    have h := Good.weight (incR_inj a b) rl ((emb a b).injective.comp lin) r
    simpa [weight] using h
  simp only [test,of_apply,map_sum,mul_sum]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun r => ?_
  have h : Rel (mask G v p q r) (emb a b (mask G v p q r)) := by
    unfold mask
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (G.bit (.inl (p,q)) (starC v r)) with e|e
    · rw [e,map_zero,map_zero]; exact Good.zero
    rw [e,map_one,map_one]; exact Good.one
  convert ((((((wx p).mul (wy q)).mul (wl r)).mul h).mul
    ((rx p).pow (u.1.val+i.1.val))).mul ((ry q).pow (u.2.1.val+i.2.1.val))).mul
      ((rl r).pow (u.2.2.val+i.2.2.val)) using 1
  simp only [wt,deg,map_mul,map_pow,pow_add,mul_pow]; ring

def fa (a b : ℕ) (r : O a × Fin m) := (t a b) ^ r.2.val
def fb (a b : ℕ) (r : O b × Fin l) := (t a b)⁻¹ ^ r.2.val

lemma ra (r : O a × Fin m) (i : Box l m (a+b+1)) :
    Rel (zeroA a b l m r i) (fa a b r * deg a b i * emb a b (zeroA a b l m r i)) := by
  simp only [zeroA,of_apply]
  split
  next h =>
    convert ((rx r.1).pow i.1.val).mul ((rl (.inl r.1)).pow i.2.2.val) using 1
    simp only [fa,h,deg,mul_pow,map_mul,map_pow]
    have e := pow_ne_zero i.2.1.val (tau_ne (K a b))
    rw [inv_pow];field_simp [e]
  simp only [map_zero,mul_zero];exact Good.zero

lemma rb (r : O b × Fin l) (i : Box l m (a+b+1)) :
    Rel (zeroB a b l m r i) (fb a b r * deg a b i * emb a b (zeroB a b l m r i)) := by
  simp only [zeroB,of_apply]
  split
  next h =>
    convert ((ry r.1).pow i.2.1.val).mul ((rl (.inr r.1)).pow i.2.2.val) using 1
    simp only [fb,h,deg,mul_pow,map_mul,map_pow]
    have e := pow_ne_zero i.1.val (tau_ne (K a b))
    rw [inv_pow];field_simp [e]
  simp only [map_zero,mul_zero];exact Good.zero

#print axioms rtest
end
end Harborth.TwoOdd47.Paired

