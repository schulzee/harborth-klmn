import StripDiag
import StripParallelDefs

/-! Strip descent, T1.1. At an A or B vertex the strip factor is nonzero
on distinct incident edges. A vanishing moment recovers the missing
diagonal value of the quotient. Every edge has such an endpoint. -/
namespace Harborth.BasePaper.Pencil.Strip.Radial
open Harborth.Collision Harborth.Upper MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n a b c : ℕ} {Q : Collision.Poly K}

def Contact (L : Nodes K l m n) (R : Parallel.Form K l m n) (J : Collision.Poly K) :=
  ∀ e d, Parallel.Hit R e d → value J (point L e) (point L d) = 0

def Ker (L : Nodes K l m n) (R : Parallel.Form K l m n) (a b c : ℕ) (J : Collision.Poly K) :=
  Support a b c J ∧ Alternating J ∧ Contact L R J

private lemma recover_star {I : Type} [Fintype I] [DecidableEq I]
    {x : I → K} (hx : Function.Injective x) (p : I → K × K) (i : I)
    (off : ∀ j, j ≠ i → value Q (p i) (p j) = 0)
    (term : ∀ d ∈ Q.support, ∃ k : ℕ, k + 2 ≤ Fintype.card I ∧
      ∃ t : K, ∀ j, value (monomial d (coeff d Q)) (p i) (p j) = t * x j ^ k) :
    ∀ j, value Q (p i) (p j) = 0 := by
  have z : ∑ j, (den x j)⁻¹ * value Q (p i) (p j) = 0 := by
    unfold value
    rw [as_sum Q]
    simp only [map_sum,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun d hd => ?_
    obtain ⟨k,hk,t,ht⟩ := term d hd
    rw [← mul_zero t,← moment x hx k hk,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold value at ht
    rw [ht]
    ring
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by rw [off j ne,mul_zero])] at z
  intro j
  by_cases ne : j = i
  · subst j
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero (den_ne hx i))
  exact off j ne

variable (L : Nodes K l m n) (D : Parallel.Form K l m n)

theorem contact_starA (cap : b+c+2 ≤ m+n)
    (hQ : Support a b c Q) (h : Contact L D (δC K * Q)) (i : Fin l) (u v) :
    value Q (point L (starA i u)) (point L (starA i v)) = 0 := by
  have pt (j) : point L (starA i j) = (nodeA L i j,L.s i) := by cases j <;> rfl
  refine recover_star (Q := Q) (injA L i) (fun j => point L (starA i j)) u ?_ ?_ v
  · intro j ne
    have meet : Parallel.Hit D (starA i u) (starA i j) := by
      left
      cases u <;> cases j <;> simp [Separate,ends,starA]
    have z := h _ _ meet
    unfold value at z
    rw [map_mul] at z
    apply (mul_eq_zero.mp z).resolve_left
    rw [pt,pt]
    simpa [δC,← sub_mul,← CharTwo.sub_eq_add] using
      mul_ne_zero (sub_ne_zero.mpr ((injA L i).ne ne.symm)) (L.ns i)
  · intro d hd
    have bound := (hQ d (mem_support_iff.mp hd)).2.1
    refine ⟨d 2,by simp; omega,coeff d Q * nodeA L i u ^ d 0 * L.s i ^ d 1 * L.s i ^ d 3,?_⟩
    intro j
    rw [value,pt,pt,eval_monomial,exp_prod]
    simp
    ring

theorem contact_starB (cap : a+c+2 ≤ l+n)
    (hQ : Support a b c Q) (h : Contact L D (δC K * Q)) (i : Fin m) (u v) :
    value Q (point L (starB i u)) (point L (starB i v)) = 0 := by
  have pt (j) : point L (starB i j) = (L.t i,nodeB L i j) := by cases j <;> rfl
  refine recover_star (Q := Q) (injB L i) (fun j => point L (starB i j)) u ?_ ?_ v
  · intro j ne
    have meet : Parallel.Hit D (starB i u) (starB i j) := by
      left
      cases u <;> cases j <;> simp [Separate,ends,starB]
    have z := h _ _ meet
    unfold value at z
    rw [map_mul] at z
    apply (mul_eq_zero.mp z).resolve_left
    rw [pt,pt]
    simpa [δC,← mul_sub,← CharTwo.sub_eq_add] using
      mul_ne_zero (L.nt i) (sub_ne_zero.mpr ((injB L i).ne ne))
  · intro d hd
    have bound := (hQ d (mem_support_iff.mp hd)).2.2.1
    refine ⟨d 3,by simp; omega,coeff d Q * L.t i ^ d 0 * nodeB L i u ^ d 1 * L.t i ^ d 2,?_⟩
    intro j
    rw [value,pt,pt,eval_monomial,exp_prod]
    simp
    ring

theorem edge_diagonal (L : Nodes K (2*a+1) (2*b+1) (2*(c+1)))
    (D : Parallel.Form K (2*a+1) (2*b+1) (2*(c+1)))
    (hQ : Support a b c Q) (h : Contact L D (δC K * Q)) :
    ∀ e, value Q (point L e) (point L e) = 0 := by
  rintro (⟨i,j⟩|⟨j,k⟩|⟨k,i⟩)
  · exact contact_starA L D (by omega) hQ h i (.inl j) (.inl j)
  · exact contact_starB L D (by omega) hQ h j (.inr k) (.inr k)
  · exact contact_starA L D (by omega) hQ h i (.inr k) (.inr k)

#print axioms edge_diagonal
end
end Harborth.BasePaper.Pencil.Strip.Radial

