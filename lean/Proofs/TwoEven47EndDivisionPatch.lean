import TwoEven47EndDivisionAlternation
import TwoEven47DivisionShift

/-! R95 (8.9). Keep the completion split in the two y coordinates. -/
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

theorem py_xi (k : ℕ) (f : Poly a b) : py k (xi * f) = xi * py k f := by
  induction f using by_mono with
  | h =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
    simp only [add_mul,mono_mul,py,map_add,onMono_apply,zero_add]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_rho (k : ℕ) (f : Poly a b) : py k (rho f) = rho (py k f) := by
  induction f using by_mono with
  | h => simp only [rho_mono,py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_y (k : ℕ) (f : Poly a b) : py k (X 1 * f) = py k (X 3 * f) := by
  have h := py_eta k f
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at h
  exact h

theorem py_rev_y (k : ℕ) (f : Poly a b) :
    py k (X 1 * rev f) = rho (py k (X 1 * f)) := by
  rw [py_y,show X 3 * rev f = rev (X 1 * f) by simp [rev,flip],
    ← py_base k (rev _),py_rev,py_rho,py_base]


def totalY (T : Tail a b) (i : ℕ) := X 3 * shift T i
def totalD (T : Tail a b) (i : ℕ) := X 3 * coeffs T i

theorem totalY_step (H : Regular G T) (k i : ℕ) :
    py k (totalY T i) = py k (totalD T i) + xi * py k (totalY T (i+1)) := by
  rw [← py_xi,← map_add]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have e : totalY T i + (totalD T i + xi * totalY T (i+1)) =
      eta * (X 2 * X 3 * next T i) := by
    unfold totalY totalD
    rw [step H i,shift_next H]
    unfold xi theta v eta
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [e,py_eta]

def alt (f : Poly a b) := f + rho f
def patch (H : Ready G T J) (i : ℕ) :=
  py b (X 1 * term H i) + alt (py b (totalY T i))

theorem patch_zero (H : Ready G T J) : patch H 0 = py b (X 3 * center T J) := by
  have m : py b (X 1 * py 0 J) = py b (X 1 * J) := by
    obtain ⟨q,hq⟩ := py_dvd J
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← map_add,← mul_add,hq,mul_left_comm,py_eta]
  rw [patch,term_zero,m,totalY,shift_zero,← py_y,center,← py_y b (J + _),
    mul_add,mul_add,map_add,map_add,py_rev_y,alt]

theorem patch_step (v : Valid H i) :
    xi * patch H (i+1) = patch H i + alt (py b (totalD T i)) := by
  unfold patch alt
  rw [v.eq,mul_left_comm (X 1),py_xi,totalY_step H.toRegular b i,map_add,map_mul rho,rho_xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]


def outer (a b : ℕ) : Pred := fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b
def inner (a b : ℕ) : Pred := fun x y s t => x+1<a ∧ s+1<a ∧ y<b ∧ t≤b

lemma outer_split (h : f ∈ span a b (outer a b)) : py b f ∈ span a b (outer a b) := by
  apply span_map _ h
  intro x y s t p
  rw [py,onMono_apply]
  apply mono_mem; unfold outer at *; omega

lemma outer_t (h : f ∈ central a b) : X 3 * f ∈ span a b (outer a b) := by
  rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  exact shift_mem h (by unfold outer; intros; omega)

lemma coeff_central (H : Regular G T) (i : ℕ) : coeffs T i ∈ central a b :=
  span_mono (by intros; omega) (coeffs_mem H i)

lemma d_outer (H : Regular G T) (i : ℕ) :
    py b (totalD T i) ∈ span a b (outer a b) :=
  outer_split (outer_t (coeff_central H i))

theorem outer_alt (h : f ∈ span a b (outer a b)) : alt f ∈ span a b (outer a b) := by
  refine Submodule.add_mem _ h ?_
  apply span_map rho.toLinearMap h
  intro x y s t k
  change rho (mono x y s t) ∈ _
  rw [rho_mono]
  exact mono_mem ⟨k.2.1,k.1,k.2.2⟩

theorem inner_div (h : xi * f ∈ span a b (outer a b)) : f ∈ span a b (inner a b) := by
  apply span_iff.mpr
  intro m hm
  have nz : f ≠ 0 := by rintro rfl; simp at hm
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have k (i : Fin 4) (r : ℕ) (u : ∀ n : Fin 4 →₀ ℕ, outer a b (n 0) (n 1) (n 2) (n 3) →
      n i ≤ r) : degreeOf i (xi : Poly a b) + m i ≤ r := by
    refine le_trans (Nat.add_le_add_left
      (degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm) _) ?_
    rw [← degreeOf_mul_eq nx nz]
    exact degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp h n hn)

  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero nx nz)
  have z := span_iff.mp h n hn
  unfold outer at z
  have dx := k 0 (a-1) (fun _ p => Nat.le_sub_one_of_lt p.1)
  have ds := k 2 (a-1) (fun _ p => Nat.le_sub_one_of_lt p.2.1)
  have dy := k 1 (b-1) (fun _ p => Nat.le_sub_one_of_lt p.2.2.1)
  have dt := k 3 b (fun _ p => p.2.2.2)
  have one (i j : Fin 4) (hij : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne hij,degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  rw [xi,one 0 2 (by decide)] at dx
  rw [xi,add_comm (X 0),one 2 0 (by decide)] at ds

  unfold inner; omega

theorem patch_mem (v : ∀ r < i, Valid H r) : patch H i ∈ span a b (outer a b) := by
  induction i with
  | zero => rw [patch_zero]; exact outer_split (outer_t H.cen)
  | succ i ih =>
    refine span_mono (P:=inner a b) (by unfold inner outer; intros; omega) (inner_div ?_)
    rw [patch_step (v i (by omega))]
    exact Submodule.add_mem _ (ih (fun r hr => v r (by omega))) (outer_alt (d_outer H.toRegular i))

#print axioms patch_mem
end
end Harborth.TwoEven47.Inject.Division
