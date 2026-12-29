import EvenScalarSupport
import EvenScalarDegrees
import EvenStage

namespace Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

theorem translated_iff (F y G H : ℤ) :
    translated F y G H ↔ EvenStage.colFirst 2 F y G H := by
  unfold translated trans caps EvenStage.colFirst EvenStage.rowFirst EvenStage.translated EvenStage.caps
  dsimp
  simp only [max_comm (0:ℤ)]
  tauto

theorem Box.sum {ι : Type} [Fintype ι] {p q r : ℕ} (T : ι → Tri K)
    (h : ∀ i, Box p q r (T i)) :
    Box p q r (fun x v y => ∑ i, T i x v y) := by
  classical
  suffices ∀ s : Finset ι, Box p q r (fun x v y => ∑ i ∈ s, T i x v y) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- The three variables are s,v,Y. -/
def term (c : K) (e g h : ℕ) : Tri K := fun x v y => c * (x^e * v^g * y^h)

theorem term_box {c : K} {e g h l m n : ℕ} (deg : c ≠ 0 → e ≤ l ∧ g ≤ m ∧ h ≤ n) :
    Box l m n (term c e g h) := by
  by_cases z : c = 0
  · unfold term; simp only [z,zero_mul]
    exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  obtain ⟨a,b,c'⟩ := deg z
  exact (Box.konst c).mul (Box.powers _ _ _) (by omega) (by omega) (by omega)

abbrev Index (a d : ℕ) := Fin (a+2) × Fin (d+2) × Fin (a+2)
def part (a d : ℕ) (J : Coeff K) (f : ℕ) : Tri K := fun x v y =>
  ∑ i : Index a d, term (J f i.1 i.2.1 i.2.2) i.1 i.2.1 i.2.2 x v y

theorem part_U {J : Coeff K} (s : Supported a d J) :
    Box (a-3) (d-3) (a-4) (part a d J (d+1)) := by
  apply Box.sum
  intro i
  apply term_box
  intro z
  have := U_caps (s _ _ _ _ z)
  omega

theorem part_three {J : Coeff K} (s : Supported 3 d J) :
    part 3 d J (d+1) = 0 := by
  funext x v y
  apply Finset.sum_eq_zero
  intro i _
  have z : J (d+1) i.1 i.2.1 i.2.2 = 0 := by
    by_contra t
    have := U_caps (s _ _ _ _ t)
    omega
  simp [term,z]

theorem part_D {J : Coeff K} (s : Supported a d J) :
    Box (a-1) (d-2) (a-3) (part a d J d) := by
  apply Box.sum
  intro i
  apply term_box
  intro z
  have := D_caps (s _ _ _ _ z)
  omega

/-- Coefficient of u^p v^q s^e Y^h in the polynomial part of J/(u+v)
for the only needed powers p ≥ d-2. The original u degree is at most d+1. -/
def A (J : Coeff K) (p q e h : ℕ) : K :=
  ∑ i : Fin 3, if i.val ≤ q then J (p+1+i.val) e (q-i.val) h else 0

theorem A_nonzero {J : Coeff K} {p q e h : ℕ} (w : A J p q e h ≠ 0) :
    ∃ i : ℕ, i ≤ q ∧ J (p+1+i) e (q-i) h ≠ 0 := by
  obtain ⟨i,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero w
  split at nz
  next i' => exact ⟨i,i',nz⟩
  next => exact (nz rfl).elim

theorem A_low {J : Coeff K} (s : Supported a d J) (hd : 3 ≤ d) {q e h : ℕ}
    (w : A J (d-2) q e h ≠ 0) :
    q ≤ d-1 ∧ e ≤ a+1 ∧ h ≤ a+1 ∧ e+h ≤ 2*a-2 := by
  obtain ⟨i,le,z⟩ := A_nonzero w
  have := (s _ _ _ _ z).1
  unfold caps at this
  omega

theorem A_high {J : Coeff K} (s : Supported a d J) (hd : 3 ≤ d) {q e h : ℕ}
    (w : A J (d-1) q e h ≠ 0) :
    q ≤ d-2 ∧ e ≤ a-1 ∧ h ≤ a-3 ∧ e+h ≤ 2*a-4 := by
  obtain ⟨i,le,z⟩ := A_nonzero w
  have := (s _ _ _ _ z).1
  unfold caps at this
  have : d - 1 + 1 + i = d ∨ d - 1 + 1 + i = d+1 := by omega
  rcases this with eq|eq <;> rw [eq] at z
  · have := D_caps (s _ _ _ _ z)
    omega
  · have := U_caps (s _ _ _ _ z)
    omega

theorem A_top {J : Coeff K} (s : Supported a d J) {p q e h : ℕ}
    (hp : d ≤ p) (w : A J p q e h ≠ 0) :
    p = d ∧ q+3 ≤ d ∧ e+3 ≤ a ∧ h+4 ≤ a := by
  obtain ⟨i,le,z⟩ := A_nonzero w
  have := (s _ _ _ _ z).1
  unfold caps at this
  have eq : p+1+i = d+1 := by omega
  rw [eq] at z
  have := U_caps (s _ _ _ _ z)
  omega

#print axioms translated_iff
#print axioms A_high
end
end Harborth.EvenScalar
