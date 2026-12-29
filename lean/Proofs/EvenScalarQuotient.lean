import EvenScalarFull
namespace Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}

/-- Bounds at stage i obtained by lowering the two separate row caps
and the total row cap of the original support at fixed column powers. -/
def StageCaps (a d i : ℕ) (J : Coeff K) :=
  ∀ f e g h, J f e g h ≠ 0 →
    f ≤ d+1 ∧ g ≤ d+1 ∧ f+g+2 ≤ 2*d ∧
    e+i ≤ a+1 ∧ h+i ≤ a+1 ∧ e+h+i+2 ≤ 2*a ∧
    e+g+i+3 ≤ a+d ∧ f+h+i+3 ≤ a+d ∧
    (d ≤ f → e+i+1 ≤ a ∧ h+i+3 ≤ a) ∧
    (f = d+1 → e+i+3 ≤ a ∧ g+3 ≤ d ∧ h+i+4 ≤ a)

theorem Supported.start (s : Supported a d J) : StageCaps a d 0 J := by
  intro f e g h z
  have w := s _ _ _ _ z
  unfold Allowed translated trans caps at w
  dsimp at w
  omega

/-- The coefficients of the polynomial part of J/(u+v), by long division.
For Q₂ apply the same operation to Q₁, with the indices permuted. -/
def Q (d : ℕ) (J : Coeff K) (p q e h : ℕ) :=
  ∑ r ∈ Finset.range (d+2), if r ≤ q then J (p+1+r) e (q-r) h else 0

def Q₂ (d : ℕ) (J : Coeff K) :=
  Q d (fun p e q h => Q d J p q e h)

theorem Q_nonzero {p q e h : ℕ} (w : Q d J p q e h ≠ 0) :
    ∃ r ≤ q, J (p+1+r) e (q-r) h ≠ 0 := by
  obtain ⟨r,_,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero w
  split at z
  next l => exact ⟨r,l,z⟩
  next => contradiction

theorem Q_eq (s : StageCaps a d i J) (hd : 3 ≤ d)
    (p : ℕ) (hp : d-2 ≤ p) (q e h : ℕ) : Q d J p q e h = A J p q e h := by
  unfold Q A
  rw [Fin.sum_univ_eq_sum_range (fun r => if r ≤ q then J (p+1+r) e (q-r) h else 0) 3]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro r _ hr
  simp only [Finset.mem_range] at hr
  split
  · by_contra z; have := s _ _ _ _ z; omega
  rfl

theorem Q_caps (s : StageCaps a d i J) {p q e h : ℕ} (nz : Q d J p q e h ≠ 0) :
    p ≤ d ∧ p+q+3 ≤ 2*d ∧ e+h+i+2 ≤ 2*a ∧ e+i ≤ a+1 ∧ h+i ≤ a+1 ∧
    (d-2 ≤ p → h+i ≤ a) ∧ (d-1 ≤ p → e+i+1 ≤ a ∧ h+i+3 ≤ a) ∧
    (p = d → e+i+3 ≤ a ∧ h+i+4 ≤ a) := by
  obtain ⟨r,lr,z⟩ := Q_nonzero nz
  have := s _ _ _ _ z
  omega

namespace Grid
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
theorem second (ha : 3 ≤ a) (hd : 3 ≤ d) (s : StageCaps a d i J)
    (below : ∀ p < d-1, P p = 0) (st : G.StageC φ P Z) :
    S a d (Q₂ d J) Z = G.W φ (Q₂ d J) P := by
  apply G.second_square φ ha hd _ below st
  intro p q e h nz
  obtain ⟨r,lr,z⟩ := Q_nonzero nz
  have := Q_caps s z
  omega

theorem FirstData.first [CharP K 2] {F : Coeff K} (T : G.FirstData φ J F P Z)
    (ha : 3 ≤ a) (hd : 3 ≤ d) : G.X φ J = S a d (Q d J) Z + G.W φ (Q d J) P := by
  apply T.full ha hd _ (Q_eq T.supp.start hd)
  intro p q e h nz
  have := Q_caps T.supp.start nz
  omega

#print axioms second
#print axioms FirstData.first
end Grid
end
end Harborth.EvenScalar
