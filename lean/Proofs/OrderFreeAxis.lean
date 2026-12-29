import TransitiveDetector
import Mathlib.Tactic
namespace Harborth.OrderFree
open Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {N M d k : ℕ}

structure Axis (N : ℕ) where
  side : Finset (Fin N)
  base : Fin N

namespace Axis
variable (A : Axis N)
def same (i j : Fin N) : Prop := (i ∈ A.side ↔ j ∈ A.side)
instance (i j) : Decidable (A.same i j) := by unfold same; infer_instance
def near (i j : Fin N) := A.same i j ∧ i < j
instance (i j) : Decidable (A.near i j) := by unfold near; infer_instance
variable (K : Type) [Field K]
def sideBit (i : Fin N) : K := if i ∈ A.side then 1 else 0
def bit (i j : Fin N) : K := if A.near i j then 1 else 0
def atBase (i : Fin N) : K := if i = A.base then 1 else 0
end Axis

abbrev Grid (N M : ℕ) := Fin N × Fin M
abbrev Mat (K : Type) (N : ℕ) := Fin N → Fin N → K
abbrev Arr (K : Type) (N M : ℕ) := Grid N M → Grid N M → K
variable (A : Axis N) (P : Axis M)

def tensor (x : Mat K N) (y : Mat K M) : Arr K N M := fun e f => x e.1 f.1 * y e.2 f.2
def rev (x : Arr K N M) : Arr K N M := fun e f => x f e
def pair (x y : Arr K N M) : K := ∑ e, ∑ f, x e f * y e f

def Cross (e f : Grid N M) := A.near e.1 f.1 ∧ P.near f.2 e.2 ∨ A.near f.1 e.1 ∧ P.near e.2 f.2
instance (e f) : Decidable (Cross A P e f) := by unfold Cross; infer_instance

def mask (K : Type) [Field K] : Arr K N M := fun e f =>
  A.sideBit K f.1 * P.bit K e.2 f.2 + A.bit K e.1 f.1 * P.sideBit K f.2

def pathMask (K : Type) [Field K] : Arr K N M :=
  mask A P K +
  tensor (fun _ j => A.atBase K j) (fun p _ => P.sideBit K p + 1) +
  tensor (fun i _ => 1 + A.sideBit K i) (fun _ q => P.atBase K q)

def residue (K : Type) [Field K] : Arr K N M :=
  tensor (fun i _ => A.sideBit K i) (fun _ _ => 1) +
  tensor (fun i _ => A.sideBit K i) (fun _ q => P.sideBit K q) +
  tensor (fun _ _ => 1) (fun p _ => P.sideBit K p) +
  tensor (fun _ j => A.sideBit K j) (fun p _ => P.sideBit K p) +
  tensor (fun _ _ => 1) (P.bit K) + tensor (A.bit K) (fun _ _ => 1)

theorem pair_rev (x y : Arr K N M) : pair (rev x) y = pair x (rev y) := by
  unfold pair rev
  rw [Finset.sum_comm]

theorem pair_add (x y z : Arr K N M) : pair x (y+z) = pair x y + pair x z := by
  simp [pair,mul_add,sum_add_distrib]

theorem pair_tensor (x a : Mat K N) (y b : Mat K M) :
    pair (tensor x y) (tensor a b) =
    (∑ i, ∑ j, x i j * a i j) * (∑ p, ∑ q, y p q * b p q) := by
  simp only [Grid,pair,tensor,Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun p _ => ?_
  refine sum_congr rfl fun q _ => ?_
  ring

variable [CharP K 2]

theorem side_bit_eq (i j : Fin N) (hne : i ≠ j) :
    A.bit K i j + A.bit K j i = 1 + A.sideBit K i + A.sideBit K j := by
  rcases hne.lt_or_gt with h|h <;> by_cases a : i ∈ A.side <;> by_cases b : j ∈ A.side <;>
    simp [Axis.bit,Axis.near,Axis.same,Axis.sideBit,h,h.not_gt,a,b,CharTwo.add_self_eq_zero]

theorem mask_rev {i j : Fin N} {p q : Fin M} (hi : i ≠ j) (hp : p ≠ q)
    (hn : ¬ Cross A P (i,p) (j,q)) :
    mask A P K (i,p) (j,q) + mask A P K (j,q) (i,p) = residue A P K (i,p) (j,q) := by
  have a : A.bit K i j * P.bit K q p = 0 := by
    by_cases h : A.near i j
    · simp [Axis.bit, show ¬ P.near q p from fun e => hn (.inl ⟨h,e⟩)]
    simp [Axis.bit,h]
  have b : A.bit K j i * P.bit K p q = 0 := by
    by_cases h : A.near j i
    · simp [Axis.bit, show ¬ P.near p q from fun e => hn (.inr ⟨h,e⟩)]
    simp [Axis.bit,h]
  have ca : A.bit K j i = 1 + A.sideBit K i + A.sideBit K j - A.bit K i j :=
    eq_sub_of_add_eq' (side_bit_eq A i j hi)
  have cp : P.bit K q p = 1 + P.sideBit K p + P.sideBit K q - P.bit K p q :=
    eq_sub_of_add_eq' (side_bit_eq P p q hp)
  rw [cp] at a
  rw [ca] at b
  simp only [mask,residue,tensor,Pi.add_apply,ca,cp]
  have s (x : K) : 2 * x = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination a + b + s (A.sideBit K i * P.sideBit K p -
    A.bit K i j - P.bit K p q - A.bit K i j * P.sideBit K p -
    A.sideBit K i * P.bit K p q + A.bit K i j * P.bit K p q)

end
end Harborth.OrderFree
