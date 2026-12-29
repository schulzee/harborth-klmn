import TwoEven47InjectProject
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

/-! R95 §8. One finite system and the data after a successful division. -/
variable {G : B1 a b} {T : Tail a b} {f g : Poly a b} {i j : ℕ}

def tbox (a b i : ℕ) : Pred := fun x y s t =>
  s<a ∧ t<b ∧ ((i=0 ∧ x<a ∧ y<b) ∨
    (x+1<a+i ∧ y+1<b+i) ∨ (x+1<a+i ∧ y<b+i ∧ s+1<a) ∨
    (x<a+i ∧ y+1<b+i ∧ t+1<b))

def dim (a b i : ℕ) : Pred := fun x y s t => x+i<a ∧ y+i<b ∧ s<a ∧ t<b

def ordinary (a b i : ℕ) : Pred := fun x y s t => x<a+i ∧ y<b+i ∧ s<a ∧ t<b
def deep (a b : ℕ) := span a b fun x y s t => x+1<a ∧ y+1<b ∧ s+1<a ∧ t+1<b
structure Regular (G : B1 a b) (T : Tail a b) : Prop where
  size : ∀ i, T.e i ∈ span a b (dim a b i)
  van : ∀ i E, E ∈ span a b (tbox a b i) → M G (wz * T.r i * E) = 0

def center (T : Tail a b) (f : Poly a b) := f + (T.r 0 + rev (T.r 0))

structure Strong (G : B1 a b) (T : Tail a b) : Prop where
  size : ∀ i, T.e i ∈ span a b (dim a b (i+1))
  van : ∀ i E, E ∈ span a b (ordinary a b i) → M G (wz * T.r i * E) = 0

theorem Strong.reg (h : Strong G T) : Regular G T :=
  ⟨fun i => span_mono (by unfold dim; intros; omega) (h.size i),
    fun i E k => h.van _ _ (span_mono (by unfold tbox ordinary; intros; omega) k)⟩

def box (a b i : ℕ) : Pred := fun x y s t =>
  x+1 < a+i ∧ s < a ∧ y < b+i ∧ t ≤ b ∧ y+t+2 ≤ 2*b+i ∧ 1 ≤ y+t ∧ 1 ≤ i

def PositiveX (G : B1 a b) (T : Tail a b) : Prop :=
  ∀ i x y s t, box a b i x y s t → M G (xi * T.r i * mono x y s t) = 0
def PositiveY (G : B1 a b) (T : Tail a b) : Prop :=
  ∀ i x y s t, box b a i y x t s → M G (eta * T.r i * mono x y s t) = 0

theorem backwards (S : Tail a b) (C : ℕ → Prop) (z : ∀ i, S.r i = 0 → C i)
    (step : ∀ i, C (i+1) → C i) (i : ℕ) : C i := by
  obtain ⟨n,h⟩ := S.finite
  suffices ∀ j i, n ≤ i+j → C i from this n i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ j ih => exact fun i hi => step i (ih (i+1) (by omega))


def grade (a b i : ℕ) : Pred := fun x y s t =>
  ∃ d, x+i+d<a ∧ y+i+d<b ∧ s<a+d ∧ t<b+d ∧ d ≤ s ∧ d ≤ t

theorem r_mem (h : Regular G T) (i : ℕ) :
    T.r i ∈ span a b (grade a b i) := by
  induction i using backwards T with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [T.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (span_mono ?_ (h.size i)) (shift_mem ih ?_)
    · intro x y s t k; unfold dim at k; exact ⟨0,by omega⟩
    · rintro x y s t ⟨d,k⟩; exact ⟨d+1,by omega⟩

theorem stop (h : Regular G T) {i : ℕ} (hi : a ≤ i) : T.r i = 0 := by
  by_contra nz
  obtain ⟨n,hn⟩ := support_nonempty.mpr nz
  obtain ⟨d,k⟩ := span_iff.mp (r_mem h i) n hn
  omega

def shift (T : Tail a b) (j : ℕ) : Poly a b :=
  if j = 0 then T.r 0 else
  ∑ l ∈ Ico j (a+b+1), (l-1).choose (j-1) • (mono (l-j) l 0 0 * T.r l)


@[simp] theorem shift_zero (T : Tail a b) : shift T 0 = T.r 0 := by simp [shift]


def DoneX (G : B1 a b) (T : Tail a b) (J : Poly a b) : Prop :=
  eta ∣ J ∧ ∀ j, 0 < j → ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e y g h + mono g y e h) * shift T j) = 0

#print axioms r_mem

end
end Harborth.TwoEven47.Inject
