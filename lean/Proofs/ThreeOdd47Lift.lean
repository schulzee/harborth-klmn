import ThreeOdd47Sources

/-! The two source spaces are rectangular and usually distinct. Pair their
images instead of identifying their coefficient spaces. -/
namespace Harborth.ThreeOdd47
open Module LinearMap Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47 (bound_pair mix eval_step graphs dualGraphs)
open Harborth.Even47 (A F)
noncomputable section
variable {Z : Type} [Field Z]

section
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module Z V] [FiniteDimensional Z V]
  [AddCommGroup W] [Module Z W] [FiniteDimensional Z W]

theorem rank_pair (w : I → Z) (hw : ∀ i, w i ≠ 0) (f : V →ₗ[Z] (I → Z)) (g : W →ₗ[Z] (I → Z))
    (hz : ∀ x y, ∑ i, w i * f x i * g y i = 0) :
    finrank Z V + finrank Z W ≤ Fintype.card I + (finrank Z (ker f) + finrank Z (ker g)) := by
  have l := bound_pair w (LinearMap.range f) (LinearMap.range g) hw LinearMap.id (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hz x y)
  rw [LinearMap.ker_id,inf_bot_eq,inf_bot_eq,finrank_bot,add_zero,add_zero] at l
  have e := f.finrank_range_add_finrank_ker
  have t := g.finrank_range_add_finrank_ker
  omega
end

variable {a h d : ℕ}
abbrev SideA (a h j : ℕ) := Box (a+1-j) (h-j) (a+h+1)
abbrev SideB (a h j : ℕ) := Box (a-j) (h+1-j) (a+h+1)

variable [Algebra F Z] [Infinite Z]
variable (B : B1 a h (2*d+1)) (v : O d) (t : A (k a h) → Z) (u : O d → Z)
variable (φ : K a h →+* Z)
variable (U : ∀ j, O d → Submodule Z (SideA a h j → Z))
variable (V : ∀ j, O d → Submodule Z (SideB a h j → Z))
variable {I : Type} [Fintype I]
variable (w : I → Z) (f : sourceA φ u →ₗ[Z] (I → Z)) (g : sourceB φ u →ₗ[Z] (I → Z))

structure RowData : Prop where
  card : (Fintype.card I : ℤ) = mix B (ix a h)
  nonzero : ∀ i, w i ≠ 0
  orth : ∀ x y, ∑ i, w i * f x i * g y i = 0
  kerA : (finrank Z (ker f) : ℤ) ≤ D u (U 0) d
  kerB : (finrank Z (ker g) : ℤ) ≤ D u (V 0) (d+1)
  incA : ∀ j ≤ min a h, ∀ c, U j c ≤ upA B v φ j
  incB : ∀ j ≤ min a h, ∀ c, V j c ≤ upB B v φ j
  diagonal : ∀ j ≤ min a h, ∀ i ≤ d, 0 < i → D u (U j) i + D u (V j) i ≤
    D u (U (j+1)) i + D u (V (j+1)) i +
    (D u (graphs ((cut B).cells.block t v)) i + D u (dualGraphs ((cut B).cells.block t v)) i)

theorem row_steps (hu : Function.Injective u) (r : RowData B v t u φ U V w f g) :
    Steps B v t u φ (fun j => D u (U j)) (fun j => D u (V j)) where
  initial := by
    apply initial_of_mixed φ u hu B (fun j => D u (U j)) (fun j => D u (V j))
    have h := rank_pair w r.nonzero f g r.orth
    have e := (Nat.cast_le (α:=ℤ)).mpr h
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,r.card] at e
    exact e.trans (add_le_add le_rfl (add_le_add r.kerA r.kerB))
  top := fun j _ => by simp only [D_zero,add_zero]
  terminal := by
    intro i _
    have ha : IsEmpty (SideA a h (min a h+1)) := ⟨fun x => by
      have hx := x.1.isLt
      have hy := x.2.1.isLt
      omega⟩
    have hb : IsEmpty (SideB a h (min a h+1)) := ⟨fun x => by
      have hx := x.1.isLt
      have hy := x.2.1.isLt
      omega⟩
    simp only [D,finrank_zero_of_subsingleton,Nat.cast_zero,zero_add]
  evalA := fun j hj _ hi => eval_step hu _ _ (r.incA j hj) (by omega)
  evalB := fun j hj _ hi => eval_step hu _ _ (r.incB j hj) (by omega)
  diag := r.diagonal

#print axioms rank_pair
#print axioms row_steps
end
end Harborth.ThreeOdd47
