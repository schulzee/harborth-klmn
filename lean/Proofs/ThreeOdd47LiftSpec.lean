import ThreeOdd47Extension
import Even47Regular
import ThreeOdd47Systems

/-! Specialization in a common ring of rational functions regular at the
chosen labels. Denominators are required to be nonzero only after evaluation. -/
namespace Harborth.ThreeOdd47.Slot.Lim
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
  have r : N.rank ≤ M.rank := Even47.specialize_rank fst hf snd P
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at a b
  rw [← Matrix.rank] at a b
  omega

#print axioms nullity
end Good
end
end Harborth.ThreeOdd47.Slot.Lim
