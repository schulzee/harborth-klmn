import SpokeNoPoleWitness

/-! A pole with both residual caps zero is impossible. This yields the
three-line K(5,4,2h+1) base case from §6. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d h L m n : ℕ}
  {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}
  {F : PolyMat K a d h}

omit [CharP K 2] in
lemma Data.sum_high (data : Data G D F m n L) (p q : Index a d h)
    (e : U F n p q ≠ 0) : 2*h < p.k+q.k := by
  have := data.ord.support data.strict e
  have := data.strict
  omega

lemma Data.horizontal (data : Data G D F m n L) (ht : ∀ j, G.t j ≠ 0)
    (hd : 0 < d) (i : Fin (2*a+1)) (x : K) :
    Highest.form (U F n) L (G.s i) x (G.s i) = 0 := by
  apply (Highest.degree_x _ data.sum_high _ _ _).zero G.ht (by simp; omega)
  intro j
  rw [Highest.form_eq _ data.sum_high _ _ _ _ (ht j) (sum_ne G i j)]
  exact (data.inc i j).1

lemma Data.vertical (data : Data G D F m n L) (ht : ∀ j, G.t j ≠ 0)
    (j : Fin (2*d)) (y : K) :
    Highest.form (U F n) L (G.t j) (G.t j) y = 0 := by
  apply (Highest.degree_y _ data.sum_high _ _ _).zero G.hs (by simp; omega)
  intro i
  rw [Highest.form_eq _ data.sum_high _ _ _ _ (ht j) (sum_ne G i j)]
  exact (data.inc i j).2

lemma Data.caps (data : Data G D F m n L) (ht : ∀ j, G.t j ≠ 0) :
    L+1 < a ∨ L+1 < d := by
  by_contra! bad
  have hd : 0 < d := by have := data.bound; have := data.strict; omega
  obtain ⟨r,i,j,ne⟩ := data.ne
  apply ne
  rw [← Highest.form_eq _ data.sum_high _ _ _ _ (ht j) (sum_ne G i j)]
  rcases r with r|r
  · apply (Highest.degree_y _ data.sum_high _ _ _).zero
      (v:=fun _ : Fin 1 => G.s r) (fun _ _ _ => Subsingleton.elim _ _) (by simp; omega)
    exact fun _ => data.horizontal ht hd r _
  · apply (Highest.degree_x _ data.sum_high _ _ _).zero
      (v:=fun _ : Fin 1 => G.t r) (fun _ _ _ => Subsingleton.elim _ _) (by simp; omega)
    exact fun _ => data.vertical ht r _

lemma Data.small (data : Data G D F m n L) (ht : ∀ j, G.t j ≠ 0) : 3 ≤ a ∨ 3 ≤ d := by
  have := data.caps ht
  have := data.high.positive
  omega

#print axioms Data.small
end
end Harborth.BasePaper.Spoke
