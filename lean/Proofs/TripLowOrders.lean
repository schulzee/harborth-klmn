import TripGap
namespace Harborth.TripArc.Low
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
open Harborth.BasePaper.Spoke (Witness condition_of_exclusion)

def Five := ∀ {e o}, E e → 4 ≤ e → O o → ConditionI 5 e o
def Six := ∀ {x y}, O x → O y → ConditionI x 6 y

theorem family_base : Chain.Base Good := base concrete_model small_inputs TripArc.two

theorem five_condition (ex : ∀ {d h}, 2 ≤ d → ¬ Witness 2 d h 1) : Five := by
  intro e o he hi ho
  obtain ⟨d,rfl⟩ := evenRep he
  obtain ⟨h,rfl⟩ := oddRep ho
  apply condition_of_exclusion (a:=2) (by decide) (by omega)
  intro L pos _ small _ _
  obtain rfl : L = 1 := by omega
  exact ex (by omega)

theorem six_condition (one : ∀ {a h}, 2 ≤ a → ¬ Witness a 3 h 1)
    (two : ∀ {a h}, 4 ≤ a → ¬ Witness a 3 h 2) : Six := by
  intro x y hx hy
  by_cases low : x ≤ 3
  · exact small_condition hx low (by decide) hy
  obtain ⟨a,rfl⟩ := oddRep hx
  obtain ⟨h,rfl⟩ := oddRep hy
  apply condition_of_exclusion (d:=3) (by omega) (by decide)
  intro L pos _ _ small caps
  rcases (show L = 1 ∨ L = 2 by omega) with rfl|rfl
  · exact one (by omega)
  · exact two (by omega)

theorem five_bound (C : Five) {m n} (a : 0 < m) (b : 0 < n) : B Good 5 m n := by
  by_cases u : m ≤ 4
  · exact s concrete_model (family_base.low a (by decide) b u)
  by_cases v : n ≤ 4
  · exact r concrete_model (family_base.low b a (by decide) v)
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact family_base.fiveOdd x y
  · exact t concrete_model (concrete_model.a (by decide) y x (C y (by omega) x))
  · exact concrete_model.a (by decide) x y (C x (by omega) y)
  · exact concrete_model.b (by decide) x y (C y (by omega) (by omega)) (C x (by omega) (by omega))

theorem six_bound (C : Five) (S : Six) {m n} (a : 0 < m) (b : 0 < n) : B Good 6 m n := by
  by_cases u : m ≤ 4
  · exact s concrete_model (family_base.low a (by decide) b u)
  by_cases v : n ≤ 4
  · exact r concrete_model (family_base.low b a (by decide) v)
  have mix {o e} (x : O o) (y : E e) (he : 4 ≤ e) : B Good 6 o e :=
    s concrete_model (concrete_model.b x (by decide) y (concrete_model.symI (by decide) y x (C y he x)) (S x (by omega)))
  rcases show O m ∨ E m by unfold O E; omega with x | x <;>
    rcases show O n ∨ E n by unfold O E; omega with y | y
  · exact s concrete_model (concrete_model.a x (by decide) y (S x y))
  · exact mix x y (by omega)
  · exact t concrete_model (mix y x (by omega))
  · exact d concrete_model (by decide) x y (five_bound C a b) (mix (by omega) y (by omega))
      (t concrete_model (mix (by omega) x (by omega)))


#print axioms five_condition
#print axioms six_condition
#print axioms five_bound
#print axioms six_bound
end Harborth.TripArc.Low
