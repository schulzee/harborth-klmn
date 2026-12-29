import PencilBalance
import BaseReduction

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

/-- Condition I on the actual adjacent pairs and the odd independent pairs. -/
def Joint (a b c : ℕ) : Prop :=
  ∀ f, (∀ e d, ¬Separate e d → atPair L a b c f e d = 0) →
    xp L D a b c f = 0 → f = 0

abbrev allPairs (l m n : ℕ) := Edge l m n × Edge l m n

def adjacent (a b c : ℕ) :
    (AltIndex (h a b c) → K) →ₗ[K] Vec K (Fintype.card (allPairs l m n)) where
  toFun f i :=
    let p := (Fintype.equivFin (allPairs l m n)).symm i
    if Separate p.1 p.2 then 0 else atPair L a b c f p.1 p.2
  map_add' := by intros; funext; simp [atPair,pair_add]; split <;> simp
  map_smul' := by intros; funext; simp [atPair,pair_smul]

lemma adj_zero (a b c : ℕ) (f : AltIndex (h a b c) → K) :
    adjacent L a b c f = 0 ↔ ∀ e d, ¬Separate e d → atPair L a b c f e d = 0 := by
  constructor
  · intro eq e d h
    simpa [adjacent,h] using congrFun eq (Fintype.equivFin (allPairs l m n) (e,d))
  · intro eq
    funext i
    simp only [adjacent,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
    split
    · rfl
    · apply eq; assumption

def packAlt (K : Type) [Field K] (a b c : ℕ) :
    Vec K (T a b c) →ₗ[K] (AltIndex (h a b c) → K) where
  toFun x i := x (Fintype.equivFinOfCardEq (altCard _) i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [CharP K 2]

lemma joint_res (kp : Joint L D a b c) (f) (hr : restrictAll L a b c f = 0)
    (hx : xp L D a b c f = 0) : f = 0 := by
  refine kp f (fun e d h => ?_) hx
  obtain ⟨he,hd⟩ := shares h
  rw [← restriction_eval L a b c f he hd, hr]
  have hb : branch a b c (0 : Vec K (U a b c l m n)) (common e d) = 0 := rfl
  simp [atStar,hb,pairing]

def StarKernel (a b c A B C : ℕ) : Prop :=
  ∀ z, Ymap L D a b c A B C z = 0 → weighted (Xmat L A B C) (weight L) z = 0 →
    ∀ e d, ¬Separate e d → atPair L A B C (symmMap K _ z) e d = 0

def witness [Infinite K] (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (kp : Joint L D a b c) (kq : Joint L D A B C) (star : StarKernel L D a b c A B C) :
    Witness K (T a b c) (T A B C) (h A B C) (U a b c l m n) D.cr where
  e := edgeN l m n
  X := Xmat L A B C
  μ := weight L
  evalInj := matrix_inj L (by omega) (by omega) (by omega)
  weights := fun _ => μ_ne L _
  dimQ := rfl
  RP := (restrictAll L a b c).comp (packAlt K a b c)
  XP := (xp L D a b c).comp (packAlt K a b c)
  uQ := Fintype.card (allPairs l m n)
  RQ := adjacent L A B C
  XQ := xq L D A B C
  Y := Ymap L D a b c A B C
  balance := fun x t => balance L D hl hm hn (packAlt K a b c x) t
  kernelP := by
    intro x h1 h2
    have eq := joint_res L D kp (packAlt K a b c x) h1 h2
    funext i
    obtain ⟨j,rfl⟩ := (Fintype.equivFinOfCardEq (altCard (h a b c))).surjective i
    exact congrFun eq j
  kernelQ := fun y h1 h2 => kq y ((adj_zero L _ _ _ y).mp h1) (xq_ker L D _ _ _ y h2)
  star := fun z hy hz => (adj_zero L _ _ _ _).mpr (star z hy hz)

#print axioms witness
end
end Harborth.BasePaper.Pencil
