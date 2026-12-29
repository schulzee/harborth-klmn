import EvenScalarExact
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)
variable (T : Fin (2*a) → Tournament (Fin (2*d))) (J : ℕ → Coeff K)

/-- #202 inputs that remain after the square and division proofs.
The prescribed row quotient fixes every stage. -/
structure StageInputs : Prop where
  cols : G.IndependentCols
  step : ∀ i, J (i+1) = next (J i)
  supp : Supported a d (J 0)
  keys : AllTiers a d (G.functional φ ψ (J 0))
  exchange : ∀ i, (G.run φ ψ T J).Before G φ i → StageCaps a d i (J i) → Exchange (J i)
  A : ∀ i, (G.run φ ψ T J).Before G φ i → (G.run φ ψ T J).Half i →
    StageCaps a d i (J i) → StageA a d (G.functional φ ψ (J i)) (G.rowMoments T (J i))

variable {G φ ψ T J}
variable [CharP K 2] [Infinite K]
variable (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
include ha hd ind bin

namespace StageInputs
variable (E : G.StageInputs φ ψ T J)
include E

omit [Infinite K] in
theorem C₁ (i : ℕ) (b : (G.run φ ψ T J).Before G φ i) (h : (G.run φ ψ T J).Half i)
    (s : StageCaps a d i (J i)) (eq : (G.run φ ψ T J).First G φ i) :
    G.StageC φ (G.P₁ (J i)) (G.moments T J i 1) :=
  C_one T ha hd ind bin s (E.exchange i b s) (E.A i b h s) eq

theorem C₂ (i : ℕ) (b : (G.run φ ψ T J).Before G φ (i+1)) (h : (G.run φ ψ T J).Half i)
    (s : StageCaps a d i (J i)) :
    Divide (J i) (J (i+1)) ∧ G.StageC φ (P₂ a d (J i)) (fun _ _ _ => 0) := by
  have prev := b.mono (show i ≤ i+1 by omega)
  have ex := E.exchange i prev s
  obtain ⟨z,c⟩ := C_two T ha hd ind bin E.cols s ex (E.A i prev h s) (b i (by omega))
  refine ⟨?_,c⟩
  rw [E.step]
  exact exact_division s (row_vanish s ex z)

/-- Every completed prefix already supplies the half needed for its
successor. This induction uses only completed prefixes, not X = 0. -/
theorem prior (i : ℕ) (b : (G.run φ ψ T J).Before G φ i) :
    StageCaps a d i (J i) ∧ (G.run φ ψ T J).Half i := by
  induction i using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨E.supp.start,.inl rfl⟩
    | succ i =>
      have prev := b.mono (show i ≤ i+1 by omega)
      obtain ⟨s,h⟩ := ih i (by omega) prev
      obtain ⟨div,two⟩ := E.C₂ ha hd ind bin i b h s
      have sc := div.caps s
      have box (j : ℕ) (hj : j ≤ i) :
          G.Boxes φ (part a d (J (j+1)) (d+1)) (part a d (J (j+1)) d) := by
        have bj := b.mono (show j ≤ i+1 by omega)
        obtain ⟨cap,half⟩ := ih j (by omega) bj
        obtain ⟨dv,c₂⟩ := E.C₂ ha hd ind bin j (b.mono (by omega)) half cap
        have c₁ := E.C₁ ha hd ind bin j bj half cap (b j (by omega)).1
        rw [G.moments_zero T cap dv 1] at c₁
        have eq := part_div (dv.caps cap) dv
        apply Complete.boxes (P₁ := G.P₁ (J j)) (P₂ := P₂ a d (J j)) ha ind bin (dv.caps cap)
        refine ⟨c₁,c₂,fun m hm => by simp [P₁,hm],?_,?_,fun m hm => by simp [P₂,hm],?_⟩
        · simp [P₁,eq]
        · simp only [P₁,if_neg (show ¬ d < d-1 by omega),if_neg (show ¬ d = d-1 by omega),eq]
          funext x v y; unfold Grid.dv w; ring
        simp [P₂,eq]
      refine ⟨sc,.inr ⟨i,rfl,?_⟩⟩
      have st := E.A i prev h s
      have vanish : G.rowMoments T (J i) = fun _ _ _ => 0 := G.moments_zero T s div 0
      rw [vanish] at st
      have first := (E.C₂ ha hd ind bin 0 (b.mono (by omega)) (.inl rfl) E.supp.start).1
      have low := G.horizontal_div φ ψ hd E.supp.start (first.caps E.supp.start) first
      have shift : BaseShift a d ((G.run φ ψ T J).E 0) := by
        intro f hf g hg e he h hh
        exact E.keys 0 (by decide) f hf g hg e he h hh
      apply next_half ha hd sc st (fun _ _ _ _ => rfl) (box i le_rfl)
        (G.horizontal_div φ ψ hd s sc div) (box 0 (by omega)) low shift
      · rintro rfl; rfl
      rintro rfl f g e h
      have eq := G.functional_div φ ψ (first.caps E.supp.start) first
      simp only [add_add_add_comm
        (G.functional φ ψ (J 1) (f+1) g (e+1) h) (G.functional φ ψ (J 1) f (g+1) (e+1) h),eq]

theorem premises : G.Premises φ ψ J (G.moments T J) := by
  refine ⟨E.supp,E.keys,
    fun i b h => E.A i b h (E.prior ha hd ind bin i b).1,?_,
    fun i b h => E.C₁ ha hd ind bin i b h (E.prior ha hd ind bin i b).1,?_⟩
  · intro i b h
    have s := (E.prior ha hd ind bin i b).1
    exact G.rowQuot_diagonal ha hd ind T s (G.rowQuot_symm s (E.exchange i b s)) (E.A i b h s)
  intro i b
  have prev := b.mono (show i ≤ i+1 by omega)
  obtain ⟨s,h⟩ := E.prior ha hd ind bin i prev
  obtain ⟨div,two⟩ := E.C₂ ha hd ind bin i b h s
  have one := E.C₁ ha hd ind bin i prev h s (b i (by omega)).1
  rw [G.moments_zero T s div 1] at one
  exact ⟨one,two,G.moments_zero T s div 0,div⟩

theorem detect : G.X φ (J 0) = 0 ↔ J 0 = 0 :=
  (E.premises ha hd ind bin).detect ha hd ind bin

#print axioms detect
end StageInputs
end
end Harborth.EvenScalar.Grid
