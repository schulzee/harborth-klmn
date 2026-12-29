import FourColumnFactorSample
import FourColumnFactorCoefficients
/-! §6 Step 1 (iv). Equal columns give the factor u+v by vector-valued
interpolation at the four nodes. The quotient keeps the factor s+Y,
expressed as a zero row diagonal. -/
namespace Harborth.BasePaper.Spoke.Four
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole
noncomputable section
variable {K : Type} [Field K] {a : ℕ}

theorem factor [CharP K 2] [Infinite K] (s : Fin (2*a+1) → K) (u : Fin 4 → K)
    (hs : Function.Injective s) (hu : Function.Injective u)
    (V : NoPole.Tensor K a 3) (ne : V ≠ 0) (total : ∀ i j, 3 < i.val+j.val → V i j = 0)
    (sym : ∀ x y z w : K, ev _ y w (sample V x z) = ev _ w y (sample V z x))
    (zero : ∀ i j r t, i=j ∨ r=t → ev _ (s r) (s t) (sample V (u i) (u j)) = 0) :
    ∃ J : NoPole.Tensor K a 2, J ≠ 0 ∧ (∀ i j, 2 < i.val+j.val → J i j = 0) ∧
      (∀ i j r, ev _ r r (J i j) = 0) ∧
      (∀ x y z w : K, ev _ y w (sample J x z) = ev _ w y (sample J z x)) ∧
      ∀ x z, sample V x z = (x+z) • sample J x z := by
  obtain ⟨hc,hr⟩ := diag_samples hs hu V zero
  have zz := series_inj hu le_rfl (c:=high V) (fun i => (diagonal V total _).trans (hc i))
  have fac (x y : K) : sample V x y = (x+y) • sample (quotient V) x y := by
    rw [divide V total zz,CharTwo.sub_eq_add]
  refine ⟨quotient V,?_,?_,?_,cancel_sym V _ sym fac,fac⟩
  · intro e
    let g : Fin (2*3) → K := fun i => Infinite.natEmbedding K i.val
    have hg : Function.Injective g := fun _ _ h => Fin.ext ((Infinite.natEmbedding K).injective h)
    apply ne
    apply sample_inj hg (by decide)
    intro i j
    rw [fac,e]; simp [sample]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [quotient]
  · intro i j r
    fin_cases i <;> fin_cases j <;> simp [quotient,hr]

#print axioms factor
end
end Harborth.BasePaper.Spoke.Four
