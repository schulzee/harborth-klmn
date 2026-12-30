import Harborth.Tools.Split
import Harborth.Count.Common.Leading
import Harborth.Count.Odd.Extension
import Harborth.OneGrid.Systems.Systems

/-!
# One grid: the first space for an odd grid: LiftFrac
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: LiftSpec, LiftMatrix, LiftLabels, LiftDim, LiftWeight, LiftZero, LiftValue, LiftScaled,
LiftTests, ZeroGoal, LiftPos, LiftFrac. Last result: `collapse`.
-/

/-! ### LiftSpec -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
noncomputable section
variable {R k L : Type} [CommRing R] [Field k] [Field L]

def Good (φ : R →+* k) (ψ : R →+* L) (x : k) (y : L) : Prop :=
  ∃ p q, ψ q ≠ 0 ∧ φ p = x * φ q ∧ ψ p = y * ψ q

namespace Good
variable {φ : R →+* k} {ψ : R →+* L} {x x' : k} {y y' : L}

theorem image (φ : R →+* k) (ψ : R →+* L) (p : R) : Good φ ψ (φ p) (ψ p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem zero : Good φ ψ 0 0 := by simpa using image φ ψ 0
theorem one : Good φ ψ 1 1 := by simpa using image φ ψ 1

theorem add (h : Good φ ψ x y) (h' : Good φ ψ x' y') : Good φ ψ (x+x') (y+y') := by
  obtain ⟨p,q,a,b,c⟩ := h
  obtain ⟨r,s,d,e,f⟩ := h'
  exact ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero a d,
    by rw [map_add,map_mul,map_mul,map_mul,b,e];ring,
    by rw [map_add,map_mul,map_mul,map_mul,c,f];ring⟩

theorem neg (h : Good φ ψ x y) : Good φ ψ (-x) (-y) := by
  obtain ⟨p,q,a,b,c⟩ := h
  exact ⟨-p,q,a,by rw [map_neg,b,neg_mul],by rw [map_neg,c,neg_mul]⟩

theorem mul (h : Good φ ψ x y) (h' : Good φ ψ x' y') : Good φ ψ (x*x') (y*y') := by
  obtain ⟨p,q,a,b,c⟩ := h
  obtain ⟨r,s,d,e,f⟩ := h'
  exact ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero a d,
    by rw [map_mul,map_mul,b,e];ring,by rw [map_mul,map_mul,c,f];ring⟩

theorem ne (h : Good φ ψ x y) (inj : Function.Injective φ) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨p,q,a,b,c⟩ := h
  intro e
  have z : p = 0 := inj (by rw [b,e,zero_mul,map_zero])
  exact mul_ne_zero hy a (by rw [← c,z,map_zero])

theorem inv (h : Good φ ψ x y) (inj : Function.Injective φ) (hy : y ≠ 0) :
    Good φ ψ x⁻¹ y⁻¹ := by
  have hx := h.ne inj hy
  obtain ⟨p,q,a,b,c⟩ := h
  exact ⟨q,p,by rw [c];exact mul_ne_zero hy a,by rw [b,inv_mul_cancel_left₀ hx],
    by rw [c,inv_mul_cancel_left₀ hy]⟩

theorem pow (h : Good φ ψ x y) (n : ℕ) : Good φ ψ (x^n) (y^n) := by
  induction n with
  | zero => simpa using (one (φ:=φ) (ψ:=ψ))
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem sum {I : Type} (s : Finset I) {f : I → k} {g : I → L}
    (h : ∀ i, Good φ ψ (f i) (g i)) : Good φ ψ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (φ:=φ) (ψ:=ψ))
  | @insert a s no ih => rw [sum_insert no,sum_insert no];exact (h a).add ih

theorem prod {I : Type} (s : Finset I) {f : I → k} {g : I → L}
    (h : ∀ i ∈ s, Good φ ψ (f i) (g i)) : Good φ ψ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (φ:=φ) (ψ:=ψ))
  | @insert a s no ih =>
    rw [prod_insert no,prod_insert no]
    exact (h _ (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

def ring (φ : R →+* k) (ψ : R →+* L) : Subring (k × L) where
  carrier := {z | Good φ ψ z.1 z.2}
  add_mem' := fun h g => add h g
  neg_mem' := fun h => neg h
  mul_mem' := fun h g => mul h g
  zero_mem' := zero
  one_mem' := one

theorem nullity {I J : Type} [Fintype I] [Fintype J] (inj : Function.Injective φ)
    {M : Matrix I J k} {N : Matrix I J L} (h : ∀ i j, Good φ ψ (M i j) (N i j)) :
    finrank k (ker M.mulVecLin) ≤ finrank L (ker N.mulVecLin) := by
  let S := ring φ ψ
  let fst := (RingHom.fst k L).comp S.subtype
  let snd := (RingHom.snd k L).comp S.subtype
  have hf : Function.Injective fst := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    refine Prod.ext hz ?_
    exact by_contra fun ne' => (ne z.property inj ne') hz
  let P : Matrix I J S := Matrix.of fun i j => ⟨(M i j,N i j),h i j⟩
  have r : N.rank ≤ M.rank := Common.specialize_rank fst hf snd P
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at a b
  rw [← Matrix.rank] at a b
  omega

end Good
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftMatrix -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

section
variable {R k Z I J P U : Type} [CommRing R] [Field k] [Field Z]
  [Fintype I] [Fintype J] [Fintype P] [Fintype U] {φ : R →+* k} {ψ : R →+* Z}

theorem Good.weight [CharP Z 2] [DecidableEq I]
    (inj : Function.Injective φ) {x : I → k} {y : I → Z}
    (h : ∀ i, Good φ ψ (x i) (y i)) (hy : Function.Injective y) (i : I) :
    Good φ ψ (Common.weight x i) (Common.weight y i) := by
  apply Good.prod
  intro r hr
  exact ((h i).add (h r)).inv inj (fun eq => (mem_erase.mp hr).1
    (hy (CharTwo.add_eq_zero.mp eq).symm))

theorem Good.specialize (inj : Function.Injective φ)
    {A : Matrix P I k} {M : Matrix J I k} {C : Matrix J U k}
    {A' : Matrix P I Z} {M' : Matrix J I Z} {C' : Matrix J U Z}
    (az : ∀ p i, Good φ ψ (A p i) (A' p i))
    (mt : ∀ j i, Good φ ψ (M j i) (M' j i))
    (cz : ∀ j u, Good φ ψ (C j u) (C' j u))
    (full : Function.Injective C'.mulVecLin) :
    finrank k (coeffs A M C) ≤ finrank Z (coeffs A' M' C') := by
  have h := Good.nullity (M:=fromBlocks M C A 0) (N:=fromBlocks M' C' A' 0)
    (ψ:=ψ) inj (by
      rintro (j|p) (i|u)
      · exact mt j i
      · exact cz j u
      · exact az p i
      exact Good.zero)
  rw [multiplier_kernel,multiplier_kernel,ker_eq_bot.mpr full,finrank_bot] at h
  omega

variable [DecidableEq J]
def scale (n : ℕ) (e : I → ℕ) : (I → Fr k) →ₗ[Fr k] (I → Fr k) where
  toFun f i := inc (Polynomial.X : Polynomial k) ^ min (e i) n * f i
  map_add' := by intros;ext i;simp [mul_add]
  map_smul' := by intros;ext i;simp [mul_left_comm]

omit [Fintype I] in
theorem scale_inj (n : ℕ) (e : I → ℕ) :
    Function.Injective (scale (k:=k) n e) := by
  have nz : inc (Polynomial.X : Polynomial k) ≠ 0 :=
    (map_ne_zero_iff _ inc_inj).mpr Polynomial.X_ne_zero
  intro f g h
  funext i
  exact mul_left_cancel₀ (pow_ne_zero _ nz) (congrFun h i)

def reduced (n : ℕ) (e : I → ℕ) (S : Submodule (Fr k) (I → Fr k)) :=
  Trace.red (S.map (scale n e))

theorem dim_reduced (n : ℕ) (e : I → ℕ) (S : Submodule (Fr k) (I → Fr k)) :
    finrank k (reduced n e S) = finrank (Fr k) S := by
  rw [reduced,Trace.rank_red]
  exact (Submodule.equivMapOfInjective _ (scale_inj n e) S).finrank_eq.symm
end

abbrev Ext (a b : ℕ) := Fr (K a b)
abbrev emb (a b : ℕ) : K a b →+* Ext a b := algebraMap _ _
def labA : T a b → Ext a b :=
  Sum.elim (fun p => eps (K a b) * emb a b (x p)) (fun q => (emb a b (y q))⁻¹)
def labB : T a b → Ext a b :=
  Sum.elim (fun p => (emb a b (x p))⁻¹) (fun q => eps (K a b) * emb a b (y q))

lemma x_ne (p : O a) : x (h:=b) p ≠ 0 := (independent a b).ne_zero _
lemma y_ne (q : O b) : y (a:=a) q ≠ 0 := (independent a b).ne_zero _

lemma apart_eps {k : Type} [Field k] {x y : k} (hy : y ≠ 0) :
    eps k * algebraMap k (Fr k) x ≠ (algebraMap k (Fr k) y)⁻¹ := by
  intro e
  have h := ((eps_red.mul (Red.const x)).mul (Red.const y))
  rw [e,inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k (Fr k)).injective).mpr hy)] at h
  obtain ⟨p,q,hq,hp,hv⟩ := h
  have eq := inc_inj (hp.trans (one_mul _))
  rw [eq,zero_mul,zero_mul,zero_mul] at hv
  exact hq hv

lemma tau_ne (k : Type) [Field k] : eps k ≠ 0 :=
  (map_ne_zero_iff _ inc_inj).mpr Polynomial.X_ne_zero

lemma labA_inj : Function.Injective (labA (a:=a) (b:=b)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (xin ((emb a b).injective (mul_left_cancel₀ (tau_ne _) h)))
  · exact (apart_eps (y_ne t) h).elim
  · exact (apart_eps (y_ne q) h.symm).elim
  exact congrArg Sum.inr (yin ((emb a b).injective (inv_injective h)))

lemma labB_inj : Function.Injective (labB (a:=a) (b:=b)) := by
  rintro (p|q) (r|t) h
  · exact congrArg Sum.inl (xin ((emb a b).injective (inv_injective h)))
  · exact (apart_eps (x_ne p) h.symm).elim
  · exact (apart_eps (x_ne r) h).elim
  exact congrArg Sum.inr (yin ((emb a b).injective (mul_left_cancel₀ (tau_ne _) h)))
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftLabels -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Ring (a b : ℕ) := MvPolynomial (T a b ⊕ T a b) F
def hom (z : T a b → Ext a b) : Ring a b →+* Ext a b :=
  (MvPolynomial.aeval (R:=F) (Sum.elim (fun i => emb a b (node (.inl i))) z)).toRingHom

def evalA (z : T a b → Ext a b) (l m : ℕ) :
    Matrix (O a × Fin m) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun r f => if r.2 = f.2.1 then
    emb a b (x r.1) ^ f.1.val * z (.inl r.1) ^ f.2.2.val else 0

def evalB (z : T a b → Ext a b) (l m : ℕ) :
    Matrix (O b × Fin l) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun r f => if r.2 = f.1 then
    emb a b (y r.1) ^ f.2.1.val * z (.inr r.1) ^ f.2.2.val else 0

def moment (G : B1 a b 1) (z : T a b → Ext a b) (l m L N : ℕ) :
    Matrix (Box L N (a+b+1)) (Box l m (a+b+1)) (Ext a b) :=
  Matrix.of fun g f => ∑ p : O a, ∑ q : O b, ∑ t : T a b,
    weight (emb a b ∘ x) p * weight (emb a b ∘ y) q * weight z t * emb a b (mask G 0 p q t) *
    emb a b (x p) ^ (f.1.val+g.1.val) * emb a b (y q) ^ (f.2.1.val+g.2.1.val) *
    z t ^ (f.2.2.val+g.2.2.val)

def spaceA (G : B1 a b 1) (j : ℕ) := coeffs
  (evalA (labA (a:=a) (b:=b)) (a+1-j) (b-j))
  (moment G labA (a+1-j) (b-j) (a+j) (b+1+j))
  (evalB labA (a+j) (b+1+j))ᵀ
def spaceB (G : B1 a b 1) (j : ℕ) := coeffs
  (evalB (labB (a:=a) (b:=b)) (a-j) (b+1-j))
  (moment G labB (a-j) (b+1-j) (a+1+j) (b+j))
  (evalA labB (a+1+j) (b+j))ᵀ

def limA (G : B1 a b 1) (j : ℕ) := reduced a (fun i => i.2.2.val) (spaceA G j)
def limB (G : B1 a b 1) (j : ℕ) := reduced b (fun i => i.2.2.val) (spaceB G j)

abbrev incR (a b : ℕ) : Ring a b →+* K a b := algebraMap _ _
theorem incR_inj (a b : ℕ) : Function.Injective (incR a b) := IsFractionRing.injective _ _
variable (z : T a b → Ext a b)
theorem x_good (p : O a) : Good (incR a b) (hom z) (x p) (emb a b (x p)) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inl (.inl p)))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem y_good (p : O b) : Good (incR a b) (hom z) (y p) (emb a b (y p)) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inl (.inr p)))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem lam_good (p : T a b) : Good (incR a b) (hom z) (lam p) (z p) := by
  have h := Good.image (incR a b) (hom z) (MvPolynomial.X (.inr p))
  unfold hom at *
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X] at h
  exact h

theorem mask_good (G : B1 a b 1) (p : O a) (q : O b) (t : T a b) :
    Good (incR a b) (hom z) (mask G 0 p q t) (emb a b (mask G 0 p q t)) := by
  unfold mask
  generalize G.bit _ _ = v
  rcases (show ∀ v : F, v = 0 ∨ v = 1 by decide) v with rfl|rfl
  · rw [map_zero,map_zero];exact Good.zero
  rw [map_one,map_one];exact Good.one

theorem goodA (r f) : Good (incR a b) (hom z) (zeroA a b l m r f) (evalA z l m r f) := by
  simp only [zeroA,evalA,of_apply]
  split
  · exact ((x_good z _).pow _).mul ((lam_good z _).pow _)
  exact Good.zero

theorem goodB (r f) : Good (incR a b) (hom z) (zeroB a b l m r f) (evalB z l m r f) := by
  simp only [zeroB,evalB,of_apply]
  split
  · exact ((y_good z _).pow _).mul ((lam_good z _).pow _)
  exact Good.zero

theorem goodM (G : B1 a b 1) (hz : Function.Injective z) (g f) :
    Good (incR a b) (hom z) (test G 0 l m L N g f) (moment G z l m L N g f) := by
  simp only [test,moment,of_apply]
  refine Good.sum _ fun p => Good.sum _ fun q => Good.sum _ fun t => ?_
  have l₁ := Good.weight (incR_inj a b) (x_good z) ((emb a b).injective.comp xin) p
  have l₂ := Good.weight (incR_inj a b) (y_good z) ((emb a b).injective.comp yin) q
  have l₃ := Good.weight (incR_inj a b) (lam_good z) hz t
  exact ((((((l₁.mul l₂).mul l₃).mul (mask_good z G p q t)).mul
    ((x_good z _).pow _)).mul ((y_good z _).pow _)).mul ((lam_good z _).pow _))
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftDim -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

theorem vanish_inv {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (hn : ∀ i, u i ≠ 0) (hm : a < m) (hk : a < L)
    (f : O a → Z) (h : ∀ i : Fin m, ∀ j : Fin L, ∑ p, u p ^ i.val * (u p)⁻¹ ^ j.val * f p = 0) :
    f = 0 := by
  have z : (fun p => (u p)⁻¹ ^ a * f p) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro n
    have b : n.val < 2*a+1 := n.isLt
    by_cases low : n.val ≤ a
    · rw [← h ⟨0,by omega⟩ ⟨a-n.val,by omega⟩]
      apply sum_congr rfl;intro p _
      simp only [pow_zero,one_mul]
      conv_lhs => lhs; lhs; rhs; rw [show a = n.val+(a-n.val) by omega]
      rw [pow_add]
      field_simp [hn] <;> rw [one_div,inv_pow,mul_comm _ (f p),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hn p)),mul_one]
    rw [← h ⟨n.val-a,by omega⟩ ⟨0,by omega⟩]
    apply sum_congr rfl;intro p _
    simp only [pow_zero,mul_one]
    conv_lhs => rw [show n.val=n.val-a+a by omega,pow_add]
    field_simp [hn] <;> rw [one_div,inv_pow,mul_comm _ (f p),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hn p)),mul_one]
  funext p
  exact (mul_eq_zero.mp (show (u p)⁻¹ ^ a * f p = 0 from congrFun z p)).resolve_left
    (pow_ne_zero _ (inv_ne_zero (hn p)))

theorem fullB (a b j : ℕ) :
    Function.Injective (evalB (labA (a:=a) (b:=b)) (a+j) (b+1+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp yin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne i))
    (show b < b+1+j by omega) (show b < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalB,labA,Fintype.sum_prod_type,ite_mul] using z)) p

theorem fullA (a b j : ℕ) :
    Function.Injective (evalA (labB (a:=a) (b:=b)) (a+1+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp xin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne i))
    (show a < a+1+j by omega) (show a < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalA,labB,Fintype.sum_prod_type,ite_mul] using z)) p

theorem dimA (G : B1 a b 1) (j : ℕ) :
    qA G 0 j ≤ finrank (K a b) (limA G j) := by
  rw [limA,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodA labA) (goodM labA G labA_inj)
    (fun i r => goodB labA r i) (fullB a b j)

theorem dimB (G : B1 a b 1) (j : ℕ) :
    qB G 0 j ≤ finrank (K a b) (limB G j) := by
  rw [limB,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodB labB) (goodM labB G labB_inj)
    (fun i r => goodA labB r i) (fullA a b j)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftWeight -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

section
variable {Z : Type} [Field Z] (X : O a → Z) (Y : O b → Z) (τ : Z)
def special : T a b → Z := Sum.elim (fun p => τ * X p) (fun q => (Y q)⁻¹)
lemma scaled_weight_left (nz : ∀ q, Y q ≠ 0) (nt : τ ≠ 0) (p : O a) :
    τ ^ (2*a) * weight (special X Y τ) (.inl p) =
    weight X p * (∏ q, Y q) * (∏ q, (1 + τ * X p * Y q)⁻¹) := by
  have spl : weight (special X Y τ) (.inl p) =
      (∏ r ∈ univ.erase p, (τ*X p + τ*X r)⁻¹) * ∏ q, (τ*X p + (Y q)⁻¹)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [special]
  have eq (q) : (τ*X p + (Y q)⁻¹)⁻¹ = Y q * (1 + τ * X p * Y q)⁻¹ := by
    rw [show τ*X p+(Y q)⁻¹=(1+τ*X p*Y q)/Y q by field_simp [nz];ring,
      inv_div,div_eq_mul_inv]
  rw [spl,← mul_assoc,show τ ^(2*a) = ∏ _ ∈ univ.erase p, τ by simp [O],← prod_mul_distrib]
  have v (r) : τ * (τ*X p + τ*X r)⁻¹ = (X p + X r)⁻¹ := by
    rw [← mul_add,mul_inv,← mul_assoc,mul_inv_cancel₀ nt,one_mul]
  simp_rw [eq,v]
  rw [prod_mul_distrib,mul_assoc]
  rfl

lemma scaled_weight_right (nz : ∀ q, Y q ≠ 0) (q : O b) :
    weight (special X Y τ) (.inr q) =
    weight Y q * Y q ^ (2*(a+b)) * (∏ r, Y r) * (∏ p, (1 + τ * X p * Y q)⁻¹) := by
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
    O,Fintype.card_fin,weight,Nat.add_sub_cancel]
  rw [← prod_erase_mul univ Y (mem_univ q)]
  rw [pow_succ,pow_mul (Y q) 2 (a+b),pow_add,pow_mul (Y q) 2 a,pow_mul (Y q) 2 b]
  ring
end
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftZero -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Vec0 (a b : ℕ) := Box a (b+1) (a+b+1) → K a b

def lead0 (f : Vec0 a b) : Poly a b :=
  ∑ i, if i.2.2.val ≤ b then f i • mono i.1.val i.2.1.val 0 i.2.2.val else 0

def wide0 (f : Vec0 a b) : Poly a b :=
  ∑ i, if b ≤ i.2.2.val then f i • mono i.1.val i.2.1.val (a+b-i.2.2.val) 0 else 0

variable (G : B1 a b 1)

def atB (P : Poly a b) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ t : O b, weight x p * weight y q * weight y t *
    mask G 0 p q (.inr t) * x p ^ e * y q ^ g * y t ^ h * atPair (p,q) (p,t) P

def atA (P : Poly a b) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ s : O a, weight x p * weight y q * weight x s *
    mask G 0 p q (.inl s) * x p ^ e * y q ^ g * x s ^ h * atPair (p,q) (s,q) P

structure ZeroTests : Prop where
  diag : ∀ f ∈ limB G 0, ∀ p q, atPair (p,q) (p,q) (lead0 f) = 0
  low : ∀ f ∈ limB G 0, ∀ e g h : ℕ, e ≤ a → g < b → h < b →
    atB G (lead0 f) e g h = 0
  high : ∀ f ∈ limB G 0, ∀ e g h : ℕ, e < a → g < b → h < a →
    (if h+1=a then atB G (lead0 f) e g b else 0) + atA G (xi * wide0 f) e g h = 0

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftValue -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev Index (a b l m : ℕ) := Box l m (a+b+1)
abbrev Vect (a b l m : ℕ) := Index a b l m → Ext a b
abbrev SpecVec (a b l m : ℕ) := Index a b l m → K a b

def value (z : T a b → Ext a b) (f : Vect a b l m) (p : O a) (q : O b) (t : T a b) :=
  ∑ i, f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val * z t ^ i.2.2.val

def Normal (n : ℕ) (f : Vect a b l m) (u : SpecVec a b l m) :=
  ∀ i, Red (eps (K a b) ^ min i.2.2.val n * f i) (u i)

theorem representative {S : Submodule (Ext a b) (Vect a b l m)} {n : ℕ}
    {u : SpecVec a b l m} (h : u ∈ reduced n (fun i => i.2.2.val) S) :
    ∃ f ∈ S, Normal n f u := by
  obtain ⟨g,⟨f,hf,eq⟩,c⟩ := h
  refine ⟨f,hf,?_⟩
  intro i
  have e : eps (K a b) ^ min i.2.2.val n * f i = inc (g i) := congrFun eq i
  rw [e,← c i]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using Red.poly (g i)

theorem vanB {z : T a b → Ext a b} {f : Vect a b l m}
    (hf : f ∈ ker (evalB z l m).mulVecLin) (p : O a) (q : O b) :
    value z f p q (.inr q) = 0 := by
  let U := (evalB z l m).mulVecLin f
  have hU : U = 0 := hf
  have e : value z f p q (.inr q) =
      ∑ r : Fin l, emb a b (x p) ^ r.val * U (q,r) := by
    simp only [U,mulVecLin_apply,mulVec,dotProduct,evalB,of_apply,
      mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hU]

abbrev ZVec (a b : ℕ) := Vect a b a (b+1)
variable {f : ZVec a b} {u : Vec0 a b}

theorem lead_eval (h : Normal b f u) (p : O a) (q t : O b) :
    Red (value labB f p q (.inr t)) (atPair (p,q) (p,t) (lead0 u)) := by
  rw [lead0,map_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (x p)).pow i.1.val)).mul
    ((Red.const (y q)).pow i.2.1.val)).mul ((Red.const (y t)).pow i.2.2.val)).mul
      (eps_red.pow (i.2.2.val-b))
  convert z using 1
  · change f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val *
      (eps (K a b) * emb a b (y t)) ^ i.2.2.val = _
    have eq : eps (K a b)^i.2.2.val =
        eps (K a b) ^ min i.2.2.val b * eps (K a b)^(i.2.2.val-b) := by
      rw [← pow_add,show min i.2.2.val b + (i.2.2.val-b) = i.2.2.val by omega]
    rw [mul_pow,eq];ring
  by_cases m : i.2.2.val ≤ b
  · simp [m,at_mono,Nat.sub_eq_zero_of_le m,mul_assoc]
  simp [m,zero_pow (by omega : i.2.2.val-b ≠ 0)]

theorem wide_eval (h : Normal b f u) (p s : O a) (q : O b) :
    Red (eps (K a b)^b * emb a b (x s) ^ (a+b) * value labB f p q (.inl s))
      (atPair (p,q) (s,q) (wide0 u)) := by
  rw [wide0,map_sum,value,mul_sum]
  apply Red.sum; intro i _
  have z := ((((h i).mul ((Red.const (x p)).pow i.1.val)).mul
    ((Red.const (y q)).pow i.2.1.val)).mul ((Red.const (x s)).pow (a+b-i.2.2.val))).mul
      (eps_red.pow (b-i.2.2.val))
  have k := i.2.2.isLt
  convert z using 1
  · change eps (K a b)^b * emb a b (x s) ^ (a+b) *
        (f i * emb a b (x p) ^ i.1.val * emb a b (y q) ^ i.2.1.val *
        (emb a b (x s))⁻¹ ^ i.2.2.val) = _
    have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne s)
    rw [inv_pow,pow_sub₀ _ nz (by omega : i.2.2.val ≤ a+b)]
    have eq : eps (K a b)^b = eps (K a b) ^ min i.2.2.val b * eps (K a b)^(b-i.2.2.val) := by
      rw [← pow_add,show min i.2.2.val b + (b-i.2.2.val) = b by omega]
    rw [eq];ring
  by_cases m : b ≤ i.2.2.val
  · simp [m,at_mono,Nat.sub_eq_zero_of_le m,mul_assoc]
  simp [m,zero_pow (by omega : b-i.2.2.val ≠ 0)]

def base (G : B1 a b 1) (t : T a b) (p : O a) (q : O b) (e g : ℕ) :=
  weight x p * weight y q * mask G 0 p q t * x p ^ e * y q ^ g

def raw (G : B1 a b 1) (z : T a b → Ext a b) (v : Vect a b l m) (e g h : ℕ) :=
  ∑ p : O a, ∑ q : O b, ∑ t : T a b, emb a b (base G t p q e g) *
    (weight z t * z t ^ h * value z v p q t)

theorem raw_eval (G : B1 a b 1) (z : T a b → Ext a b) (v : Vect a b l m)
    (e : Fin L) (g : Fin N) (h : Fin (a+b+1)) :
    (moment G z l m L N).mulVecLin v (e,g,h) = raw G z v e.val g.val h.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,moment,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  simp only [base,value,mul_sum,pow_add,weight,map_mul,map_pow,map_prod,map_inv₀,map_add,
    Function.comp_apply]
  apply sum_congr rfl;intro i _
  ring

theorem raw_multiplier {G : B1 a b 1} (hf : f ∈ spaceB G 0) :
    ∃ d : O a × Fin b → Ext a b, ∀ (e : Fin (a+1)) (g : Fin b) (h : Fin (a+b+1)),
      raw G labB f e.val g.val h.val =
      ∑ s : O a, emb a b (x s) ^ e.val * (emb a b (x s))⁻¹ ^ h.val * d (s,g) := by
  obtain ⟨d,k⟩ := hf.2
  simp only [Nat.add_zero,Nat.sub_zero] at k
  refine ⟨d,?_⟩
  intro e g h
  rw [← raw_eval G labB f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalA,of_apply]
  simp [labB,Fintype.sum_prod_type,ite_mul]
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftScaled -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

def xprod (a b : ℕ) := ∏ p : O a, x (h:=b) p

lemma xprod_ne (a b : ℕ) : xprod a b ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => x_ne _

lemma weight_swap (i : T b a) : weight (labB (a:=a) (b:=b)) i.swap =
    weight (special (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))) i := by
  have eq (i : T b a) : labB (a:=a) (b:=b) i.swap =
      special (emb a b ∘ y) (emb a b ∘ x) (eps (K a b)) i := by cases i <;> rfl
  simp only [weight,erase_cond]
  rw [← (Equiv.sumComm (O b) (O a)).prod_comp]
  have e (x : T b a) : x.swap = i.swap ↔ x = i := (Equiv.sumComm (O b) (O a)).injective.eq_iff
  simp only [Equiv.sumComm_apply,eq,e]

lemma cutoff_red (v w : K a b) :
    Red (1+eps (K a b) * emb a b v * emb a b w)⁻¹ 1 := by
  have r := Red.one.add ((eps_red.mul (Red.const v)).mul (Red.const w))
  simpa using r.inv (by simp)

lemma red_r (t : O b) : Red (eps (K a b) ^ (2*b) * weight labB (.inr t))
    (weight y t * xprod a b) := by
  have z := scaled_weight_left (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)) eps_ne t
  rw [← weight_swap] at z
  simp only [Sum.swap,Sum.elim_inl,Sum.elim_inr] at z
  rw [z]
  have h : Red (∏ q, (1+eps (K a b)*emb a b (y t)*emb a b (x q))⁻¹)
      (∏ _ : O a, (1 : K a b)) := Red.prod fun q _ => cutoff_red _ _
  rw [prod_const_one] at h
  have hh := (Red.const (weight y t * xprod a b)).mul h
  rw [mul_one] at hh
  simpa only [xprod,weight,map_prod,map_mul,map_inv₀,map_add,Function.comp_apply] using hh

lemma red_l (s : O a) : Red (weight labB (.inl s) : Ext a b)
    (weight x s * x s ^ (2*(a+b)) * xprod a b) := by
  have z := scaled_weight_right (emb a b ∘ y) (emb a b ∘ x) (eps (K a b))
    (fun p => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)) s
  rw [← weight_swap,add_comm b a] at z
  simp only [Sum.swap,Sum.elim_inl,Sum.elim_inr] at z
  rw [z]
  have h : Red (∏ q, (1+eps (K a b)*emb a b (y q)*emb a b (x s))⁻¹)
      (∏ _ : O b, (1 : K a b)) := Red.prod fun q _ => cutoff_red _ _
  rw [prod_const_one] at h
  have hh := (Red.const (weight x s * x s ^ (2*(a+b)) * xprod a b)).mul h
  rw [mul_one] at hh
  simpa only [xprod,weight,map_prod,map_mul,map_pow,map_inv₀,map_add,Function.comp_apply] using hh

variable {f : ZVec a b} {u : Vec0 a b} {n h : ℕ}
lemma scale_r (k : Normal b f u) (lo : 2*b ≤ n+h) (p : O a) (q t : O b) :
    Red (eps (K a b)^n * (weight labB (.inr t) * labB (.inr t)^h * value labB f p q (.inr t)))
      (xprod a b * 0^(n+h-2*b) * (weight y t * y t ^ h * atPair (p,q) (p,t) (lead0 u))) := by
  have z := (((eps_red.pow (n+h-2*b)).mul (red_r (a:=a) t)).mul
    ((Red.const (y t)).pow h)).mul (lead_eval k p q t)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lo,pow_add] at z
  convert z using 1
  · simp only [labB,Sum.elim_inr,mul_pow,emb];ring
  ring

lemma scale_l (k : Normal b f u) (lo : b ≤ n) (hh : h ≤ a+b) (p s : O a) (q : O b) :
    Red (eps (K a b)^n * (weight labB (.inl s) * labB (.inl s)^h * value labB f p q (.inl s)))
      (xprod a b * 0^(n-b) * (weight x s * x s ^ (a+b-h) * atPair (p,q) (s,q) (wide0 u))) := by
  have z := (((eps_red.pow (n-b)).mul (red_l (b:=b) s)).mul
    (((Red.const (x s)).inv (x_ne s)).pow (h+(a+b)))).mul (wide_eval k p s q)
  convert z using 1
  · change eps (K a b)^n * (weight labB (.inl s) * (emb a b (x s))⁻¹ ^ h *
        value labB f p q (.inl s)) = _
    rw [pow_add _ h,inv_pow _ (a+b)]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel lo,pow_add]
    have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne s)
    field_simp
  rw [inv_pow,← mul_assoc,← mul_assoc]
  have eq : x (h:=b) s ^ (2*(a+b)) * (x s ^ (h+(a+b)))⁻¹ = x s ^ (a+b-h) := by
    rw [← pow_sub₀ _ (x_ne s) (by omega),show 2*(a+b)-(h+(a+b))=a+b-h by omega]
  rw [← eq];ring

theorem raw_red (G : B1 a b 1) (k : Normal b f u) (lo : b ≤ n)
    (hi : 2*b ≤ n+h) (hh : h ≤ a+b) (e g : ℕ) :
    Red (eps (K a b)^n * raw G labB f e g h)
      (xprod a b * 0^(n-b) * atA G (wide0 u) e g (a+b-h) +
       xprod a b * 0^(n+h-2*b) * atB G (lead0 u) e g h) := by
  simp only [raw,atA,atB,mul_sum,Fintype.sum_sum_type,mul_add,sum_add_distrib]
  apply Red.add
  · apply Red.sum; intro p _
    apply Red.sum; intro q _
    apply Red.sum; intro s _
    have v := (Red.const (base G (.inl s) p q e g)).mul (scale_l k lo hh p s q)
    convert v using 1
    · rw [mul_left_comm]
    unfold base;ring
  apply Red.sum; intro p _
  apply Red.sum; intro q _
  apply Red.sum; intro t _
  have v := (Red.const (base G (.inr t) p q e g)).mul (scale_r k hi p q t)
  convert v using 1
  · rw [mul_left_comm]
  unfold base;ring
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftTests -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev High (a : ℕ) := Fin (a+1) × Fin (a+1)

theorem interpolate {Z : Type} [Field Z] {v : O a → Z} (hv : Function.Injective v)
    (nz : ∀ i, v i ≠ 0) (b : ℕ) (f : O a → Z) :
    ∃ c : High a → Z, ∀ p,
      f p = ∑ i, c i * (v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)) := by
  let M : Matrix (O a) (High a) Z :=
    Matrix.of fun p i => v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)
  have inj : Function.Injective Mᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    have h := vanish_inv hv nz (m:=a+1) (L:=a+1) (by omega) (by omega)
      (fun i => (v i)⁻¹ ^ b * d i) (by
        intro i j
        have z := congrFun hd (i,j)
        simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,M,of_apply,pow_add,
          Pi.zero_apply] at z
        rw [← z]
        apply sum_congr rfl;intro p _
        ring)
    exact funext fun p => (mul_eq_zero.mp (show (v p)⁻¹ ^ b * d p = 0 from congrFun h p)).resolve_left
      (pow_ne_zero _ (inv_ne_zero (nz p)))
  have full : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full f
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable {f : ZVec a b} {u : Vec0 a b} {G : B1 a b 1} {e g h : ℕ}

theorem low_eq (hf : f ∈ spaceB G 0) (he : e ≤ a) (hg : g < b) (hh : h < b) :
    ∃ c : High a → K a b, raw G labB f e g h =
      ∑ i, emb a b (c i) * raw G labB f i.1.val g (b+i.2.val) := by
  obtain ⟨d,eq⟩ := raw_multiplier hf
  obtain ⟨c,hc⟩ := interpolate (xin (a:=a) (h:=b)) x_ne b
    (fun p => x p ^ e * (x p)⁻¹ ^ h)
  refine ⟨c,?_⟩
  have eq' (i : High a) := eq i.1 ⟨g,hg⟩ ⟨b+i.2.val,by omega⟩
  simp only at eq'
  rw [eq ⟨e,by omega⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
  simp only [eq',mul_sum]
  rw [sum_comm (γ:=High a)]
  apply sum_congr rfl; intro p _
  have z := congrArg (emb a b) (hc p)
  simp only [map_mul,map_pow,map_inv₀,map_sum] at z
  rw [z,sum_mul]
  apply sum_congr rfl;intro i _
  ring

theorem low_test (hf : f ∈ spaceB G 0) (k : Normal b f u) (he : e ≤ a) (hg : g < b)
    (hh : h < b) : atB G (lead0 u) e g h = 0 := by
  obtain ⟨c,eq⟩ := low_eq hf he hg hh
  have top (i : High a) : Red
      (eps (K a b)^(2*b-h) * raw G labB f i.1.val g (b+i.2.val)) 0 := by
    have z := raw_red (n:=2*b-h) (h:=b+i.2.val) G k (by omega) (by omega) (by omega) i.1.val g
    simpa [zero_pow (by omega : 2*b-h-b ≠ 0),
      zero_pow (by omega : 2*b-h+(b+i.2.val)-2*b ≠ 0)] using z
  have z := raw_red (n:=2*b-h) (h:=h) G k (by omega) (by omega) (by omega) e g
  have t : Red (eps (K a b)^(2*b-h) * raw G labB f e g h) 0 := by
    rw [eq,mul_sum]
    have r : Red (∑ i, eps (K a b)^(2*b-h) * (emb a b (c i) * raw G labB f i.1.val g (b+i.2.val)))
        (∑ _ : High a, (0 : K a b)) := by
      apply Red.sum;intro i _
      rw [mul_left_comm]
      simpa using (Red.const (c i)).mul (top i)
    simpa using r
  have hz := (z.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simpa [zero_pow (by omega : 2*b-h-b ≠ 0),show 2*b-h+h-2*b=0 by omega,xprod_ne] using hz

theorem high_eq (hf : f ∈ spaceB G 0) (he : e < a) (hg : g < b) (hh : h < a) :
    raw G labB f (e+1) g (a+b-h) = raw G labB f e g (a+b-h-1) := by
  obtain ⟨d,eq⟩ := raw_multiplier hf
  rw [eq ⟨e+1,by omega⟩ ⟨g,hg⟩ ⟨a+b-h,by omega⟩,
    eq ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+b-h-1,by omega⟩]
  apply sum_congr rfl;intro p _
  simp only
  have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)
  rw [pow_succ,show a+b-h=a+b-h-1+1 by omega,pow_succ _ (a+b-h-1),
    Nat.add_sub_cancel]
  field_simp

theorem atA_xi (G : B1 a b 1) (P : Poly a b) (e g h : ℕ) :
    atA G (xi * P) e g h = atA G P (e+1) g h + atA G P e g (h+1) := by
  simp only [atA,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro s _
  simp [atPair,xi,pow_succ];ring

theorem high_test (hf : f ∈ spaceB G 0) (k : Normal b f u) (he : e < a)
    (hg : g < b) (hh : h < a) :
    (if h+1=a then atB G (lead0 u) e g b else 0) + atA G (xi * wide0 u) e g h = 0 := by
  have r := raw_red (n:=b) (h:=a+b-h) G k le_rfl (by omega) (by omega) (e+1) g
  have s := raw_red (n:=b) (h:=a+b-h-1) G k le_rfl (by omega) (by omega) e g
  rw [high_eq hf he hg hh] at r
  have z := (r.add s).eq_zero (CharTwo.add_self_eq_zero _)
  simp only [Nat.sub_self,pow_zero,mul_one,zero_pow (by omega : b+(a+b-h)-2*b ≠ 0),
    mul_zero,zero_mul,add_zero,show a+b-(a+b-h) = h by omega,
    show a+b-(a+b-h-1) = h+1 by omega] at z
  rw [atA_xi]
  apply (mul_eq_zero.mp (show xprod a b * _ = 0 from ?_)).resolve_left (xprod_ne _ _)
  by_cases eq : h+1=a
  · rw [if_pos eq]
    rw [show a+b-h-1=b by omega,show b+b-2*b=0 by omega,pow_zero,mul_one] at z
    rw [← z];ring
  rw [if_neg eq]
  rw [zero_pow (by omega : b+(a+b-h-1)-2*b ≠ 0),mul_zero,zero_mul,add_zero] at z
  simpa only [mul_add,zero_add] using z

theorem zeroTests (G : B1 a b 1) : ZeroTests G where
  diag u hu p q := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact (lead_eval k p q q).eq_zero (vanB hf.1 p q)
  low u hu _ _ _ he hg hh := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact low_test hf k he hg hh
  high u hu _ _ _ he hg hh := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact high_test hf k he hg hh

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### ZeroGoal -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

structure ZeroSpaces (A B : Submodule (K a b) (Poly a b)) : Prop where
  size : b0 G 0 ≤ (finrank (K a b) A : ℤ) + finrank (K a b) B
  finA : FiniteDimensional (K a b) A
  finB : FiniteDimensional (K a b) B
  dimA : A ≤ span a b (fun i j s t => i < a ∧ j < b ∧ s < a ∧ t = b)
  dimB : B ≤ span a b (fun i j s t => i < a ∧ j < b ∧ s = a ∧ t < b)
  vanA : ∀ f ∈ A, ∀ E ∈ span a b (testA a b 0), M G (wz * f * E) = 0
  vanB : ∀ f ∈ B, ∀ E ∈ span a b (testB a b 0), M G (wz * f * E) = 0
  mixed : ∀ f ∈ A, ∀ g ∈ B, M G (wz * f * g) = 0
end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftPos -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable (G : B1 a b 1)

def kindA (a b j i : ℕ) : Pred := fun x y s t =>
  y+j < b ∧ ((x+j < a ∧ s < a ∧ t = b) ∨ (x+i ≤ a ∧ s+1 = a ∧ t < b))

def diagA (D : Poly a b) := ∀ p q t, atPair (p,q) (p,t) D = 0
def boxA (a b j : ℕ) : Pred := fun x y s t =>
  x < a+j ∧ y ≤ b+j ∧ s ≤ a ∧ t ≤ b

def kindB (a b j i : ℕ) : Pred := fun x y s t =>
  x+j < a ∧ ((y+j < b ∧ t < b ∧ s = a) ∨ (y+i ≤ b ∧ t+1 = b ∧ s < a))

def diagB (D : Poly a b) := ∀ p q s, atPair (p,q) (s,q) D = 0
def boxB (a b j : ℕ) : Pred := fun x y s t =>
  y < b+j ∧ x ≤ a+j ∧ t ≤ b ∧ s ≤ a

structure PosA (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindA a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = xi * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    x ≤ a+1 ∧ x+j ≤ a+1+m ∧ y+j < b ∧ s ≤ a ∧ t ≤ b)
  diag : ∀ m, diagA (N m)
  test : ∀ m D, D ∈ span a b (boxA a b j) → diagB D → M G (U m * D) = 0

structure PosB (j : ℕ) (T : Tail a b) where
  high : ∀ i, j < i → T.r i = 0
  kind : ∀ i, T.e i ∈ span a b (kindB a b j i)
  N : ℕ → Poly a b
  U : ℕ → Poly a b
  start : U 0 = N 0
  step : ∀ m, U (m+1) = N (m+1) + v * U m
  tail : ∀ i, i ≤ j → U (j-i) = eta * T.r i
  bounds : ∀ m, N m ∈ span a b (fun x y s t =>
    y ≤ b+1 ∧ y+j ≤ b+1+m ∧ x+j < a ∧ t ≤ b ∧ s ≤ a)
  diag : ∀ m, diagB (N m)
  test : ∀ m D, D ∈ span a b (boxB a b j) → diagA D → M G (U m * D) = 0

structure PosFamilies where
  A : ∀ j, Fin (qA G 0 j) → Tail a b
  B : ∀ j, Fin (qB G 0 j) → Tail a b
  posA : ∀ j, 1 ≤ j → ∀ k, PosA G j (A j k)
  posB : ∀ j, 1 ≤ j → ∀ k, PosB G j (B j k)
  indA : ∀ j, 1 ≤ j → LinearIndependent (K a b) (fun k => (A j k).e j)
  indB : ∀ j, 1 ≤ j → LinearIndependent (K a b) (fun k => (B j k).e j)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### LiftFrac -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Common (F weight)
open Harborth.Lists.OrderOne.Shift Harborth.Splitting Harborth.Common.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

section
variable {Z : Type} [Field Z] [CharP Z 2] (Y : O b → Z) (z : Z)
lemma frac_sum (hy : Function.Injective Y) (nz : z ≠ 0)
    (sep : ∀ q, 1+z*Y q ≠ 0) (h : ℕ) (hh : h ≤ 2*b) :
    ∑ q, weight Y q * Y q ^ h * (1+z*Y q)⁻¹ =
    z ^ (2*b) * (z⁻¹) ^ h * ∏ q, (1+z*Y q)⁻¹ := by
  let W : O b ⊕ Unit → Z := Sum.elim Y (fun _ => z⁻¹)
  have eq (q) : z⁻¹ + Y q = (1 + z * Y q) / z := by field_simp
  have ne (q) : z⁻¹ ≠ Y q := fun e => sep q (by rw [← e,mul_inv_cancel₀ nz,CharTwo.add_self_eq_zero])
  have hw : Function.Injective W := by
    rintro (q|⟨⟩) (r|⟨⟩) e
    · exact congrArg _ (hy e)
    · exact False.elim (ne q e.symm)
    · exact False.elim (ne r e)
    · rfl
  have pw := Common.power hw h (by simp [O];omega)
  rw [if_neg (by simp [O];omega),Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)] at pw
  have wt (q) : weight W (.inl q) = weight Y q * (z * (1+z*Y q)⁻¹) := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,add_comm (Y q) z⁻¹,eq,div_eq_mul_inv]
  have wu : weight W (.inr default) = z ^ (2*b+1) * ∏ q, (1+z*Y q)⁻¹ := by
    simp only [weight,erase_cond]
    rw [Fintype.prod_sum_type]
    simp [W,eq,div_eq_mul_inv,prod_mul_distrib,O]
  apply mul_left_cancel₀ nz
  convert CharTwo.add_eq_zero.mp pw using 1
  · simp only [mul_sum,wt,W,Sum.elim_inl]
    apply sum_congr rfl; intros; ring
  rw [wu];simp only [W,Sum.elim_inr,pow_succ];ring

omit [CharP Z 2] in
lemma pow_left (τ X : Z) (nz : τ ≠ 0) (nx : X ≠ 0)
    (s t k h l : ℕ) (e : s+b = t+k) (lt : l ≤ b) :
    (τ*X)^(2*b) * ((τ*X)⁻¹)^(t+l) * τ^s * X^(s+h) =
    (τ⁻¹)^h * (τ*X)^k * (τ*X)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(2*b+s+h) * X^(2*b+s+h) := by simp only [pow_add];ring
    _ = τ^(t+l+k+(b+h-l)) * X^(t+l+k+(b+h-l)) := by
      rw [show 2*b+s+h=t+l+k+(b+h-l) by omega]
    _ = _ := by simp only [pow_add];ring

omit [CharP Z 2] in
lemma pow_right (τ Y : Z) (nz : τ ≠ 0) (ny : Y ≠ 0)
    (s t k h l : ℕ) (e : s+b = t+k) (lt : l ≤ b) :
    (τ*Y)^(2*a) * ((τ*Y)⁻¹)^(s+h) * τ^s * Y^(t+l) =
    τ^(2*a) * (τ⁻¹)^h * Y^(2*(a+b)) * (Y⁻¹)^k * (Y⁻¹)^(b+h-l) := by
  simp only [inv_pow,mul_pow]
  field_simp
  calc
    _ = τ^(s+h) * Y^(2*a+(t+l)+k+(b+h-l)) := by simp only [pow_add];ring
    _ = τ^(s+h) * Y^(s+h+2*(a+b)) := by
      rw [show 2*a+(t+l)+k+(b+h-l)=s+h+2*(a+b) by omega]
    _ = _ := by simp only [pow_add];ring

theorem collapse (X : O a → Z) (τ : Z) (C : T a b → Z) (hx : Function.Injective X)
    (hy : Function.Injective Y) (nz : τ ≠ 0) (nx : ∀ p, X p ≠ 0) (ny : ∀ q, Y q ≠ 0)
    (sep : ∀ p q, 1+τ*X p*Y q ≠ 0) (s t k h l : ℕ)
    (e : s+b=t+k) (sa : s ≤ a) (tb : t ≤ b) (ha : h ≤ a) (lb : l ≤ b) :
    (∏ q, Y q) * (∑ p, ∑ q,
      weight X p * weight Y q * (C (.inl p) + C (.inr q)) *
      (τ^s * X p ^ (s+h) * Y q ^ (t+l)) * (1+τ*X p*Y q)⁻¹) =
    τ^(2*a) * (τ⁻¹)^h * (∑ i,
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
          ((τ*X p)^(2*b)*((τ*X p)⁻¹)^(t+l)*τ^s*X p^(s+h)) := by rw [f];ring
      _ = _ := by
        rw [pow_left τ _ nz (nx p) s t k h l e lb,← scaled_weight_left X Y τ ny nz p]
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
        ((τ*Y q)^(2*a)*((τ*Y q)⁻¹)^(s+h)*τ^s*Y q^(t+l)) := by rw [f];ring
    _ = _ := by
      rw [pow_right (a:=a) τ _ nz (ny q) s t k h l e lb,scaled_weight_right X Y τ ny q]
      simp only [special,Sum.elim_inr,mul_right_comm τ (Y q)];ring
end
end
end Harborth.OddGrid.Slot.Lim
end
