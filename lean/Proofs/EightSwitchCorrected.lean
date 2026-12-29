import EightSwitchDefs
import EightDefs
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
variable (D : Data K (2*m+1) 8) (r : Fin (2*m+1)) (P : Poly K m)

def Corrected :=
  ∃ T : Finset (Fin 8), T.card ≤ 5 ∧ ∃ (d : Fin 8 → Fin 8 → Bool)
    (c : Fin 8 → Fin (2*m+1) → Bool) (b : Fin (2*m+1) → Fin 8 → Bool),
    ∀ a i j, j ∉ T → value P (D.u i) (D.x a) ≠ 0 → D.bit r i a j = (d i j ^^ c i a ^^ b a j)

lemma correct_diagonal (T : Finset (Fin 8)) (ht : T.card ≤ 5)
    (d : Fin 8 → Fin 8 → Bool) (c : Fin 8 → Fin (2*m+1) → Bool)
    (b : Fin (2*m+1) → Fin 8 → Bool)
    (h : ∀ a i j, i ≠ j → j ∉ T → value P (D.u i) (D.x a) ≠ 0 →
      D.bit r i a j = (d i j ^^ c i a ^^ b a j)) :
    ∃ η, Corrected (switch D η) r P := by
  let η := fun i a => D.bit r i a i ^^ c i a ^^ b a i
  refine ⟨η,T,ht,(fun i j => if i = j then η i r else d i j),c,b,?_⟩
  intro a i j hj nz
  by_cases eq : i = j
  · subst j
    simp only [switch,if_true]
    generalize η i r = w
    simp only [η]
    cases D.bit r i a i <;> cases w <;> cases c i a <;> cases b a i <;> rfl
  · simpa [switch,eq] using h a i j eq hj nz

#print axioms correct_diagonal
end
end Harborth.EvenStage.Eight
