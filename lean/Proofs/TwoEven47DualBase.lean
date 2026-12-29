import TwoEven47ExchangeReady
import TwoEven47InjectSystem

/-! R95 §§8–11. The axis exchange on the untruncated polynomial systems. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open Harborth.TwoEven47.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

abbrev dual (G : B1 a b) : B1 b a := Exchange.graph G

def swapPerm : Fin 4 ≃ Fin 4 :=
  ⟨![1,0,3,2],![1,0,3,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

def swap : Poly a b ≃+* Poly b a :=
  (mapEquiv (Fin 4) scalar).trans (renameEquiv (K b a) swapPerm).toRingEquiv

theorem swap_X (i : Fin 4) : swap (X i : Poly a b) = X (swapPerm i) := by
  simp [swap]

theorem swap_smul (c : K a b) (f : Poly a b) : swap (c • f) = scalar c • swap f := by
  simp [swap,smul_eq_C_mul]

theorem swap_mono (i j s t : ℕ) : swap (mono i j s t : Poly a b) = mono j i t s := by
  simp only [mono,map_mul,map_pow,swap_X]
  change (X 1 : Poly b a) ^ i * X 0 ^ j * X 3 ^ s * X 2 ^ t = _
  ac_rfl

theorem swap_xi : swap (xi : Poly a b) = eta := by rw [xi,map_add,swap_X,swap_X];rfl
theorem swap_eta : swap (eta : Poly a b) = xi := by rw [eta,map_add,swap_X,swap_X];rfl
theorem swap_wz : swap (wz : Poly a b) = wz := by
  change swap (xi * eta : Poly a b) = xi * eta
  rw [map_mul,swap_xi,swap_eta,mul_comm]

theorem swap_rev (f : Poly a b) : swap (rev f) = rev (swap f) := by
  induction f using by_mono with
  | h => rw [rev_mono,swap_mono,swap_mono,rev_mono]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul,swap_smul] at *; rw [i]

theorem span_swap {P Q : Pred} {f : Poly a b} (hf : f ∈ span a b P)
    (h : ∀ i j s t, P i j s t → Q j i t s) : swap f ∈ span b a Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,p,rfl⟩ := m
    rw [swap_mono]
    exact mono_mem (h _ _ _ _ p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [swap_smul];exact Submodule.smul_mem _ _ i


theorem swap_diag (f : Poly a b) : swap (diag f) = diag (swap f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [diag,swap]
  | add f g ih ik => simp only [diag,map_add] at *; rw [ih,ik]
  | mul_X f i ih =>
    simp only [diag,map_mul,rename_X,swap_X] at *
    rw [ih]
    fin_cases i <;> rfl

theorem tab_swap (f : Poly a b) : tab (swap f) = Exchange.act (tab f) := by
  induction f using by_mono with
  | h => rw [swap_mono,tab_mono,tab_mono,Exchange.act_mono]; rfl
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => rw [swap_smul,map_smul,map_smul,Exchange.act_smul,i]

theorem M_swap (G : B1 a b) (f : Poly a b) :
    M (dual G) (swap f) = scalar (M G f) := by
  change Positive.M (dual G) (tab (swap f)) = scalar (Positive.M G (tab f))
  rw [tab_swap,Exchange.mapped]

theorem vanish_swap {G : B1 a b} {f : Poly a b} (h : Vanish G f) :
    Vanish (dual G) (swap f) := by
  rw [Vanish,tab_swap]
  intro p i r q hq hr hG
  change scalar (tab f i p q r) = 0
  rw [h i p q r hr hq hG,map_zero]

#print axioms M_swap
#print axioms vanish_swap
end
end Harborth.TwoEven47.Inject
