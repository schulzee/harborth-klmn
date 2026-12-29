import FamilySwitch

namespace Harborth.Family.Switch
open MvPolynomial
variable {K : Type} [Field K]

/-- The four coefficients in the Vandermonde-cleared identity from §6.
    Its signs can be taken uniformly in characteristic two. -/
def Cleared (c d e f : K) : Prop :=
  let x := fun i : Fin 6 => (X i : MvPolynomial (Fin 6) K)
  C c * (x 1 - x 2) * (x 4 - x 5) * (x 0 - x 3) +
  C d * (x 1 - x 2) * (x 3 - x 5) * (x 0 - x 4) +
  C e * (x 0 - x 2) * (x 4 - x 5) * (x 1 - x 3) +
  C f * (x 0 - x 2) * (x 3 - x 5) * (x 1 - x 4) = 0

theorem four {c d e f : K} (h : Cleared c d e f) : c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  unfold Cleared at h
  dsimp only at h
  have hc := congrArg (MvPolynomial.eval ![(0:K),1,0,1,0,1]) h
  have hd := congrArg (MvPolynomial.eval ![(0:K),1,0,0,1,1]) h
  have he := congrArg (MvPolynomial.eval ![(1:K),0,0,1,0,1]) h
  have hf := congrArg (MvPolynomial.eval ![(1:K),0,0,0,1,1]) h
  simp at hc hd he hf
  exact ⟨hc,hd,he,hf⟩

/-- Any two rows and two columns with disjoint sets of indices
    extend to disjoint triples in the eleven-row problem. -/
lemma fill (a b i j : Fin 11) :
    ∃ p q : Fin 11, p ∉ ({a,b,i,j} : Finset (Fin 11)) ∧ q ∉ ({a,b,i,j,p} : Finset (Fin 11)) := by
  let s : Finset (Fin 11) := {a,b,i,j}
  have hs : s.card ≤ 4 := by
    unfold s
    have h₁ := Finset.card_insert_le a ({b,i,j} : Finset (Fin 11))
    have h₂ := Finset.card_insert_le b ({i,j} : Finset (Fin 11))
    have h₃ := Finset.card_insert_le i ({j} : Finset (Fin 11))
    rw [Finset.card_singleton] at h₃
    omega
  have choose (u : Finset (Fin 11)) (hu : u.card ≤ 5) : ∃ t, t ∉ u := by
    by_contra! all
    have eq : u = Finset.univ := Finset.eq_univ_of_forall all
    simp [eq] at hu
  obtain ⟨p,hp⟩ := choose s (by omega)
  obtain ⟨q,hq⟩ := choose (insert p s) ((Finset.card_insert_le _ _).trans (by omega))
  exact ⟨p,q,hp,by simpa [s,or_assoc,or_comm,or_left_comm] using hq⟩

def minor (D : Fin 11 → Fin 11 → K) (a p i q : Fin 11) :=
  D a i - D a q - D p i + D p q

theorem decompose (D : Fin 11 → Fin 11 → K)
    (h : ∀ a b p i j q : Fin 11, a ≠ b → i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      p ∉ ({a,b,i,j} : Finset (Fin 11)) → q ∉ ({a,b,i,j,p} : Finset (Fin 11)) →
      Cleared (minor D a p i q) (minor D a p j q) (minor D b p i q) (minor D b p j q)) :
    ∃ f g : Fin 11 → K, ∀ i j, i ≠ j → D i j = f i + g j := by
  apply offdiag
  intro a b i j ai aj bi bj
  by_cases ab : a = b
  · subst a; ring
  by_cases ij : i = j
  · subst i; ring
  obtain ⟨p,q,hp,hq⟩ := fill a b i j
  obtain ⟨u,v,w,z⟩ := four (h a b p i j q ab ij ai aj bi bj hp hq)
  unfold minor at u v w z
  linear_combination u - v - w + z

#print axioms decompose
end Harborth.Family.Switch

namespace Harborth.Family.Switch
open Polynomial Harborth.Paper1
variable {K : Type} [Field K]

/-- The same diagonal correction works simultaneously for all arrays
    satisfying the paper's degree caps (9,6,9). -/
theorem collapseFromRectangles {s : Fin 11 → K} {u : Fin 8 → K}
    (hs : Function.Injective s) (hu : Function.Injective u)
    (D : Fin 11 → Fin 11 → K) (φ : Fin 11 → Fin 11 → Fin 8 → K)
    (h : ∀ l, let M := fun i j => φ i j l - D i j
      ∀ a b p i j q : Fin 11, a ≠ b → i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      p ∉ ({a,b,i,j} : Finset (Fin 11)) → q ∉ ({a,b,i,j,p} : Finset (Fin 11)) →
      Cleared (minor M a p i q) (minor M a p j q) (minor M b p i q) (minor M b p j q)) :
    ∃ η : Fin 11 → Fin 8 → K, ∀ W : Fin 11 → Fin 8 → Fin 11 → K,
      (∀ j q, ∃ P : K[X], P.natDegree ≤ 9 ∧ ∀ p, W p j q = P.eval (s p)) →
      (∀ p q, ∃ P : K[X], P.natDegree ≤ 6 ∧ ∀ j, W p j q = P.eval (u j)) →
      (∀ p j, ∃ P : K[X], P.natDegree ≤ 9 ∧ ∀ q, W p j q = P.eval (s q)) →
      ∑ p, ∑ j, ∑ q, lagrangeWeight s p * lagrangeWeight u j * lagrangeWeight s q *
        φ p q j * W p j q =
      ∑ p, ∑ j, lagrangeWeight s p ^ 2 * lagrangeWeight u j * η p j * W p j p := by
  choose f g eq using fun j => decompose (fun p q => φ p q j - D p q) (h j)
  let η := fun p j => φ p p j - D p p - f j p - g j p
  have rep (p q j) : φ p q j = D p q + f j p + g j q + if p = q then η p j else 0 := by
    by_cases pq : p = q
    · subst q; rw [if_pos rfl]; unfold η; ring
    · rw [if_neg pq]; linear_combination eq j p q pq
  refine ⟨η,?_⟩
  intro W row col last
  simp_rw [rep]
  apply collapse _ _ D (fun p j => f j p) (fun q j => g j q) η W
  · intro j q
    obtain ⟨P,d,e⟩ := row j q
    simp_rw [e]
    exact sum_lagrange_eq_zero hs (by decide) d
  · intro p q
    obtain ⟨P,d,e⟩ := col p q
    simp_rw [e]
    exact sum_lagrange_eq_zero hu (by decide) d
  · intro p j
    obtain ⟨P,d,e⟩ := last p j
    simp_rw [e]
    exact sum_lagrange_eq_zero hs (by decide) d

#print axioms collapseFromRectangles
end Harborth.Family.Switch
