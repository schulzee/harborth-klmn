import EvenScalarLaterSquare
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J F E E₀ : Coeff K}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

/-- The two horizontal moment boxes (E). -/
structure Boxes (U D : Tri K) : Prop where
  u : ∀ k ≤ a, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ U k m l = 0
  b : ∀ k < a, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ D k m l = 0

/-- Horizontal extraction of ℱ(z Jᵢ u^f v^g s^e Y^h) when the vertical
moment is zero. U and D are the coefficients at the next stage. -/
def Horiz (i : ℕ) (E : Coeff K) (U D : Tri K) :=
  ∀ f ≤ d-2, ∀ g e h, e+3 ≤ a+i →
    E f g e h = if f < d-3 then 0 else if f = d-3 then G.bracket φ U e g h
    else G.bracket φ D e g h + G.bracket φ U e (g+1) h + G.τ * G.bracket φ U e g h

variable {G φ} {U D : Tri K}

theorem Boxes.low (b : G.Boxes φ U D) (x : G.Horiz φ i E U D)
    {f g e h : ℕ} (hf : f ≤ d-2) (hg : g ≤ d+1) (sum : f+g+2 ≤ 2*d)
    (he : e < a) (hh : h ≤ a) (le : e+3 ≤ a+i) : E f g e h = 0 := by
  rw [x f hf g e h le]
  split
  · rfl
  split
  · exact b.u _ (by omega) _ hg _ (by omega)
  rw [b.b _ he _ (by omega) _ hh,b.u _ (by omega) _ (by omega) _ (by omega),
    b.u _ (by omega) _ hg _ (by omega),mul_zero,add_zero,add_zero]

def BaseShift (a d : ℕ) (E : Coeff K) :=
  ∀ f < d, ∀ g < d, ∀ e < a, ∀ h < a, E f g (e+1) h = E f g e (h+1)

theorem Boxes.shift (b : G.Boxes φ U D) (x : G.Horiz φ 0 E U D)
    (t : BaseShift a d E) (ha : 3 ≤ a) (hd : 3 ≤ d)
    {f g e h : ℕ} (hf : f ≤ d-2) (hg : g < d)
    (he : e ≤ a) (hh : h ≤ a) (le : e+h+3 ≤ 2*a) : E f g e h = 0 := by
  induction e generalizing h with
  | zero => exact b.low x hf (by omega) (by omega) (by omega) hh (by omega)
  | succ e ih =>
    by_cases lo : e+1+3 ≤ a
    · exact b.low x hf (by omega) (by omega) (by omega) hh (by omega)
    rw [t f (by omega) g hg e (by omega) h (by omega)]
    exact ih (by omega) (by omega) (by omega)

def LexHalf (J E : Coeff K) :=
  ∀ f e g h, J f e g h ≠ 0 → (f < g ∨ f = g ∧ e < h) → E f g e h = 0

theorem next_half (ha : 3 ≤ a) (hd : 3 ≤ d) (s : StageCaps a d (i+1) J)
    (st : StageA a d F (fun _ _ _ => 0))
    (expand : ∀ f g e h, E f g e h = F (f+1) g e h + F f (g+1) e h)
    (b : G.Boxes φ U D) (x : G.Horiz φ i E U D)
    {U₀ D₀ : Tri K} (b₀ : G.Boxes φ U₀ D₀) (x₀ : G.Horiz φ 0 E₀ U₀ D₀)
    (t : BaseShift a d E₀) (base : i = 0 → E = E₀)
    (link : i = 1 → ∀ f g e h, E f g (e+1) h + E f g e (h+1) = E₀ f g e h) :
    LexHalf J E := by
  intro f e g h nz ord
  have cap := s _ _ _ _ nz
  rcases ord with lt|⟨eq,_⟩
  · by_cases lo : e+3 ≤ a+i ∧ e < a
    · exact b.low x (by omega) (by omega) (by omega) lo.2 (by omega) lo.1
    by_cases zero : i = 0
    · rw [base zero]
      exact b₀.shift x₀ t ha hd (by omega) (by omega) (by omega) (by omega) (by omega)
    have one : i = 1 := by omega
    have k := link one f g (a-2) h
    rw [b₀.shift x₀ t ha hd (by omega : f ≤ d-2) (by omega : g < d)
      (by omega : a-2 ≤ a) (by omega : h ≤ a) (by omega),
      b.low x (by omega : f ≤ d-2) (by omega : g ≤ d+1) (by omega)
        (by omega : a-2 < a) (by omega : h+1 ≤ a) (by omega),
      add_zero,show a-2+1 = e by omega] at k
    exact k
  subst g
  rw [expand]
  exact (st _ (by omega) _ (by omega) _ (by omega) _ (by omega) (by omega)).symm

#print axioms next_half
end
end Harborth.EvenScalar.Grid
