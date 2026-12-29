import ArcDefs
namespace Harborth.Bip
open Harborth.Upper
open scoped Classical
noncomputable section
variable {M N : ℕ}
abbrev Edge (M N : ℕ) := Fin M × Fin N
def Indep (e d : Edge M N) := e.1 ≠ d.1 ∧ e.2 ≠ d.2
structure Drawing (M N : ℕ) where
  pos : Fin M ⊕ Fin N → Point
  inj : Function.Injective pos
  arc : Edge M N → unitInterval → Point
  cont : ∀ e, Continuous (arc e)
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e 0 = pos (.inl e.1)
  finish : ∀ e, arc e 1 = pos (.inr e.2)
  noVertex : ∀ e v, v ≠ .inl e.1 → v ≠ .inr e.2 → pos v ∉ Set.range (arc e)
  incident : ∀ e d, e ≠ d → ¬Indep e d →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) → z = pos (.inl e.1) ∨ z = pos (.inr e.2)
  once : ∀ e d, Indep e d → (Set.range (arc e) ∩ Set.range (arc d)).Subsingleton
  noTriple : ∀ e d g, Indep e d → Indep d g → Indep e g →
    ∀ z, z ∈ Set.range (arc e) → z ∈ Set.range (arc d) → z ∉ Set.range (arc g)
def meet (D : Drawing M N) (e d : Edge M N) :=
  Indep e d ∧ ¬ Disjoint (Set.range (D.arc e)) (Set.range (D.arc d))
def count (D : Drawing M N) : ℕ := (∑ e, ∑ d, if meet D e d then 1 else 0) / 2
def cr (M N : ℕ) := sInf (Set.range (@count M N))
end
end Harborth.Bip
