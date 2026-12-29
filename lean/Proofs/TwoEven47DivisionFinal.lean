import TwoEven47DivisionCancel
import TwoEven47EndDivision
import TwoEven47Derivative

/-! R95 Proposition 8.3. Induct using the interior moments. The last
x-exponent enters via the derivative after the first division. -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem px_py_diag (f : Poly a b) : px 0 (py 0 f) = diag f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [py,px,onMono_apply]
    simp [mono,diag,rename_X,pow_add]; ring
  | z => simp [diag]
  | add _ _ i k => simp only [diag,map_add] at *; rw [i,k]
  | scale _ _ i => simp only [diag,map_smul] at *; rw [i]

theorem initial (H : Ready G T J) : Valid H 0 := by
  constructor
  · rw [term_zero,← py_rev,H.sym]
  · rw [term_zero,px_py_diag,H.alt]
  · intro e he g hg h hh i hi
    rw [term_zero,col_py,shift_zero]
    exact H.start e he g hg h hh i hi

theorem cancel {k : Type} [CommRing k] [CharP k 2] (a b c d : k) :
    a+b+c+(d+a+(b+c)) = d := by
  rw [show a+b+c+(d+a+(b+c)) = d + ((a+a)+(b+b)+(c+c)) by ac_rfl]
  simp [CharTwo.add_self_eq_zero]

theorem square_identity (H : Ready G T J) (h : ∀ r ≤ j, Valid H r) :
    col G (mono 0 1 1 0 * (term H (j+1))^2) = M G (xi * X 3 * shift T (j+1)^2) := by
  have m (i : ℕ) (f g : Poly a b) : test G T i (f+g) = test G T i f + test G T i g := by
    rw [test,mul_add,map_add]; rfl
  rw [expansion H j h (alternation H j (h j le_rfl)),mask H (by omega)]
  simp only [m,sum_add_distrib]
  rw [Division.direct H.toRegular,Division.reflected H.toRegular _ (by omega),cancel]

theorem all_valid (H : Ready G T J) : ∀ j, Valid H j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact initial H
    | succ j =>
      have v := ih j (by omega)
      refine ⟨v.next_symm,alternation H j v,?_⟩
      intro e he g hg h hh i hi
      exact derivative_eq (square_identity H (fun r hr => ih r (by omega))) e he.le g hg h hh i hi

theorem vanish (H : Ready G T J) : ∀ j, term H j = 0 := by
  suffices ∀ n j, 2*a ≤ j+n → term H j = 0 from fun j => this (2*a) j (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have m : term H j ∈ span a b (bounds a b j) := (line H j).property
    by_contra z
    obtain ⟨u,hu⟩ := support_nonempty.mpr z
    have := span_iff.mp m _ hu
    unfold bounds at this; omega
  | succ n ih =>
    intro j hj
    rw [(all_valid H j).eq,ih (j+1) (by omega),mul_zero]

#print axioms square_identity
#print axioms vanish
end
end Harborth.TwoEven47.Inject.Division

namespace Harborth.TwoEven47.Inject
open Division Harborth.Even47
variable {a b : ℕ} {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem first (_ha : 2 ≤ a) (_hb : 2 ≤ b) (H : Ready G T J) : DoneX G T J := by
  constructor
  · have h := py_dvd J
    rw [← term_zero H,vanish,add_zero] at h
    exact h
  · intro j hj e he g hg h hh i hi
    cases j with
    | zero => omega
    | succ j =>
      have l := derivative_eq (square_identity (j:=j) H (fun r _ => all_valid H r)) e he g hg h hh i hi
      rw [← l,vanish,zero_mul,map_zero]

#print axioms first
end Harborth.TwoEven47.Inject
