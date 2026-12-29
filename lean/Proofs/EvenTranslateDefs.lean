import EvenStageTable
import Mathlib.RingTheory.Localization.Integer
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

abbrev I (m : ℕ) := Fin (m+1)
abbrev Array4 (R : Type) (m n : ℕ) := I m → I m → I n → I n → R
abbrev Fr (K : Type) [Field K] := FractionRing K[X]
abbrev inc : K[X] →+* Fr K := algebraMap _ _
abbrev base : K →+* Fr K := inc.comp C
lemma inc_inj : Function.Injective (inc (K:=K)) := IsFractionRing.injective _ _

def val {R : Type} [CommRing R] (A : Array4 R m n) (x y z w : R) :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x^i.val * y^j.val * z^k.val * w^l.val

def switch {R : Type} (A : Array4 R m n) : Array4 R n m := fun i j k l => A k l i j

def Alt4 {R : Type} [Zero R] (A : Array4 R m n) : Prop :=
  (∀ i j k l, A i j k l = A j i l k) ∧ ∀ i k, A i i k k = 0

lemma switched {R : Type} [Zero R] (A : Array4 R m n) (h : Alt4 A) : Alt4 (switch A) :=
  ⟨fun _ _ _ _ => h.1 _ _ _ _,fun _ _ => h.2 _ _⟩

lemma switch_ne {R : Type} [Zero R] {A : Array4 R m n} (h : A ≠ 0) : switch A ≠ 0 :=
  fun e => h (congrArg switch e)
end
end Harborth.EvenStage.OrderOne.Shift
