import EvenScalarNextExchange
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d i : ℕ}
variable {J : ℕ → EvenScalar.Coeff K}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {ψ : OrderOne.Vertical K a d} {T : Fin (2*a) → Tournament (Fin (2*d))}

structure Valid (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
    (ψ : OrderOne.Vertical K a d) (T : Fin (2*a) → Tournament (Fin (2*d)))
    (J : ℕ → EvenScalar.Coeff K) (i : ℕ) : Prop where
  caps : StageCaps a d i (J i)
  alt : Exchange (J i)
  stage : StageA a d (G.functional φ ψ (J i)) (G.rowMoments T (J i))

variable (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
variable (cols : G.IndependentCols) (step : ∀ j, J (j+1) = next (J j))
include ha hd ind bin cols step
theorem Valid.completed (v : G.Valid φ ψ T J i) (eq : (G.run φ ψ T J).Done G φ i) :
    Divide (J i) (J (i+1)) ∧ G.Boxes φ (part a d (J (i+1)) (d+1)) (part a d (J (i+1)) d) := by
  obtain ⟨z,c₂⟩ := C_two T ha hd ind bin cols v.caps v.alt v.stage eq
  have div : Divide (J i) (J (i+1)) := by
    rw [step]
    exact exact_division v.caps (row_vanish v.caps v.alt z)
  refine ⟨div,?_⟩
  have c₁ := C_one T ha hd ind bin v.caps v.alt v.stage eq.1
  rw [G.moments_zero T v.caps div 1] at c₁
  have e := part_div (div.caps v.caps) div
  apply Complete.boxes (P₁ := G.P₁ (J i)) (P₂ := P₂ a d (J i)) ha ind bin (div.caps v.caps)
  refine ⟨c₁,c₂,fun m hm => by simp [P₁,hm],?_,?_,fun m hm => by simp [P₂,hm],?_⟩
  · simp [P₁,e]
  · simp only [P₁,if_neg (show ¬ d < d-1 by omega),if_neg (show ¬ d = d-1 by omega),e]
    funext x v y; unfold Grid.dv w; ring
  simp [P₂,e]

theorem Valid.half (base : G.Valid φ ψ T J 0) (v : G.Valid φ ψ T J i)
    (keys : AllTiers a d (G.functional φ ψ (J 0)))
    (b : (G.run φ ψ T J).Before G φ (i+1)) :
    LexHalf (J (i+1)) ((G.run φ ψ T J).E i) := by
  obtain ⟨first,low⟩ := base.completed ha hd ind bin cols step (b 0 (by omega))
  obtain ⟨div,box⟩ := v.completed ha hd ind bin cols step (b i (by omega))
  have st := v.stage
  have vanish : G.rowMoments T (J i) = fun _ _ _ => 0 := G.moments_zero T v.caps div 0
  rw [vanish] at st
  have shift : BaseShift a d ((G.run φ ψ T J).E 0) := by
    intro f hf g hg e he h hh
    exact keys 0 (by decide) f hf g hg e he h hh
  apply next_half ha hd (div.caps v.caps) st (fun _ _ _ _ => rfl) box
    (G.horizontal_div φ ψ hd v.caps (div.caps v.caps) div) low
    (G.horizontal_div φ ψ hd base.caps (first.caps base.caps) first) shift
  · rintro rfl; rfl
  rintro rfl f g e h
  have eq := G.functional_div φ ψ (first.caps base.caps) first
  simp only [add_add_add_comm
    (G.functional φ ψ (J 1) (f+1) g (e+1) h) (G.functional φ ψ (J 1) f (g+1) (e+1) h),eq]

#print axioms Valid.half
end
end Harborth.EvenScalar.Grid
