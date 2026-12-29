import ThreeOdd47LiftSpec
import Even47Leading
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000


section
variable {R k Z I J P U : Type} [CommRing R] [Field k] [Field Z]
  [Fintype I] [Fintype J] [Fintype P] [Fintype U] {φ : R →+* k} {ψ : R →+* Z}

theorem Good.weight [CharP Z 2] [DecidableEq I]
    (inj : Function.Injective φ) {x : I → k} {y : I → Z}
    (h : ∀ i, Good φ ψ (x i) (y i)) (hy : Function.Injective y) (i : I) :
    Good φ ψ (Even47.weight x i) (Even47.weight y i) := by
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

#print axioms Good.specialize
#print axioms dim_reduced
#print axioms labA_inj

