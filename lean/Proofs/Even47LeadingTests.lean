import Even47LeadingScaled
namespace Harborth.Even47.Limits
open Finset Harborth.Even47.Cube LinearMap
noncomputable section
variable {a d j : ℕ} {D : B1 a d}

def horizontal (D : B1 a d) (f : A a → A d → A a → K a d) : K a d :=
  ∑ p, ∑ r, ∑ q, weight (s (d:=d)) p * weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inr (.inl p)) (.inl (r,q))) * f p q r

def vertical (D : B1 a d) (f : A d → A d → A a → K a d) : K a d :=
  ∑ i, ∑ r, ∑ q, weight (u (a:=a)) i * weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inr (.inr i)) (.inl (r,q))) * f i q r

/-- Lemma 7.4, first image, with F = wD given by its coefficients. -/
theorem separateA (ha : 0 < a) {F₀ : U a d j × Fin a → K a d}
    (hF : F₀ ∈ (limitSpace D j).map left)
    (e : Fin a) (g : Fin (d+j)) (b : Fin (a+j)) :
    horizontal D (fun p q r => gridValue F₀ (s p) r q * s p ^ e.val * u q ^ g.val *
      s r ^ b.val) = 0 := by
  obtain ⟨v,hv,rfl⟩ := hF
  obtain ⟨f,p,hf,hp⟩ := lift_limit D j hv
  have hm : Matches f v p := hp
  refine Eq.trans ?_ (testA ha hm hf (b,g) e)
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  by_cases h : r = t
  · subst r; simp [gridA_zero ha hm hf]
  rw [D.separate (.inr (.inl t)) (.inl (r,q)) (by simp [ends,h])]
  unfold fixed; ring

/-- Lemma 7.4, second image restricted to the kernel of the first. -/
theorem separateB (ha : 0 < a) {G₀ : U a d j × Fin d → K a d}
    (hG : G₀ ∈ ((limitSpace D j ⊓ ker left : Submodule (K a d) (EvalCoef a d j)).map right))
    (e : Fin d) (g : Fin (d+j)) (b : Fin (a+j)) :
    vertical D (fun i q r => gridValue G₀ (u i) r q * u i ^ e.val * u q ^ g.val *
      s r ^ b.val) = 0 := by
  obtain ⟨v,⟨hv,hk⟩,rfl⟩ := hG
  obtain ⟨f,p,hf,hp⟩ := lift_limit D j hv
  have hm : Matches f v p := hp
  refine Eq.trans ?_ (testB ha hm hf hk (b,g) e)
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  by_cases h : q = i
  · subst q; simp [gridB_zero hm hf hk]
  rw [D.separate (.inr (.inr i)) (.inl (r,q)) (by simp [ends,h])]
  unfold fixed; ring

#print axioms separateA
#print axioms separateB
end
end Harborth.Even47.Limits
