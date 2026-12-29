import TripArc
import BipExact

/-! Restrict a continuous tripartite drawing to a complete bipartite
subgraph. The chosen edge orientation may differ from the cyclic one. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.MainConjecture
open scoped Classical
noncomputable section

variable {l m n a b : ℕ}
structure Cut (l m n a b : ℕ) where
  v : Fin a ⊕ Fin b → V l m n
  inj : Function.Injective v
  edge : Bip.Edge a b → Edge l m n
  ends_eq : ∀ e, ends (edge e) = (v (.inl e.1),v (.inr e.2)) ∨
    ends (edge e) = (v (.inr e.2),v (.inl e.1))

namespace Cut
variable (C : Cut l m n a b) (D : Drawing l m n)

lemma edge_inj : Function.Injective C.edge := by
  intro e d h
  have he := congrArg ends h
  rcases C.ends_eq e with x|x <;> rcases C.ends_eq d with y|y <;>
    simp [x,y,C.inj.eq_iff] at he
  · exact Prod.ext he.1 he.2
  · exact Prod.ext he.2 he.1

theorem independent (e d) : Separate (C.edge e) (C.edge d) ↔ Bip.Indep e d := by
  rcases C.ends_eq e with x|x <;> rcases C.ends_eq d with y|y <;>
    simp [Separate,Bip.Indep,x,y,C.inj.eq_iff,and_comm]

def path (e : Bip.Edge a b) : unitInterval → Point :=
  if ends (C.edge e) = (C.v (.inl e.1),C.v (.inr e.2)) then D.arc (C.edge e)
  else D.arc (C.edge e) ∘ unitInterval.symm

theorem image (e) : Set.range (C.path D e) = Set.range (D.arc (C.edge e)) := by
  unfold path
  split
  · rfl
  exact Function.Surjective.range_comp unitInterval.symm_bijective.2 _

def draw : Bip.Drawing a b where
  pos := D.pos ∘ C.v
  inj := D.inj.comp C.inj
  arc := C.path D
  cont := by
    intro e
    unfold path
    split
    · exact D.cont _
    exact (D.cont _).comp unitInterval.continuous_symm
  simple := by
    intro e
    unfold path
    split
    · exact D.simple _
    exact (D.simple _).comp unitInterval.symm_bijective.1
  start := by
    intro e
    unfold path
    split
    · next he => simp [D.start,he]
    · next he => simp [unitInterval.symm_zero,D.finish,(C.ends_eq e).resolve_left he]
  finish := by
    intro e
    unfold path
    split
    · next he => simp [D.finish,he]
    · next he => simp [unitInterval.symm_one,D.start,(C.ends_eq e).resolve_left he]
  noVertex := by
    intro e v x y
    rw [image]
    apply D.noVertex
    all_goals rcases C.ends_eq e with u|u <;> simp [u,C.inj.eq_iff,x,y]
  incident := by
    intro e d h g z x y
    rw [image] at x y
    have hz := D.incident _ _ (C.edge_inj.ne h) (mt (C.independent e d).mp g) z x y
    rcases C.ends_eq e with u|u <;> simpa [u,or_comm] using hz
  once := by
    intro e d h
    rw [image,image]
    exact D.once _ _ ((C.independent e d).mpr h)
  noTriple := by
    intro e d g h i j z
    rw [image,image,image]
    exact D.noTriple _ _ _ ((C.independent _ _).mpr h) ((C.independent _ _).mpr i)
      ((C.independent _ _).mpr j) z

theorem meet_iff (e d) : Bip.meet (C.draw D) e d ↔ hits D (C.edge e) (C.edge d) := by
  change (Bip.Indep e d ∧ ¬Disjoint (Set.range (C.path D e)) (Set.range (C.path D d))) ↔ _
  rw [image,image,hits,independent]

theorem count_eq :
    Bip.count (C.draw D) =
    (∑ e, ∑ d, if hits D (C.edge e) (C.edge d) then 1 else 0) / 2 := by
  simp only [Bip.count,C.meet_iff]

theorem lower : Z a b ≤ Bip.count (C.draw D) := by
  rw [← (Bip.exact_formula a b).1]
  exact Nat.sInf_le (s := Set.range (@Bip.count a b)) (Set.mem_range_self _)

#print axioms lower
end Cut
end
end Harborth.TripArc
