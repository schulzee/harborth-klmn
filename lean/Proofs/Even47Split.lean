import Even47Regular

/-! §7. The coordinates other than Z are indexed by I. The two limit maps
overlap at b=a-1. Keep that coefficient only in the first image. -/
namespace Harborth.Even47.Limits
open Harborth.SplitAll Harborth.EvenStage.OrderOne.Shift Module LinearMap
noncomputable section
variable {k I : Type} [Field k] [Fintype I] {a d : ℕ}
abbrev Coeff (k I : Type) (a d : ℕ) := I × Fin (a+d) → k

def left : Coeff k I a d →ₗ[k] (I × Fin a → k) where
  toFun f i := f (i.1,⟨i.2.val,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right : Coeff k I a d →ₗ[k] (I × Fin d → k) where
  toFun f i := f (i.1,⟨a+d-1-i.2.val,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shared (ha : 0 < a) {f : Coeff k I a d} (h : f ∈ ker left) (i : I) :
    f (i,⟨a+d-1-d,by omega⟩) = 0 := by
  have e := congrFun (mem_ker.mp h) (i,⟨a-1,by omega⟩)
  change f (i,⟨a-1,_⟩) = 0 at e
  have eq : (⟨a+d-1-d,by omega⟩ : Fin (a+d)) = ⟨a-1,by omega⟩ := Fin.ext (by dsimp; omega)
  rw [eq]
  exact e

theorem disjoint : Disjoint (ker (left (k:=k) (I:=I) (a:=a) (d:=d))) (ker right) := by
  rw [Submodule.disjoint_def]
  intro f hf hg
  funext z
  obtain ⟨i,b⟩ := z
  by_cases h : b.val < a
  · exact congrFun (mem_ker.mp hf) (i,⟨b.val,h⟩)
  · have e := congrFun (mem_ker.mp hg) (i,⟨a+d-1-b.val,by omega⟩)
    let t : Fin d := ⟨a+d-1-b.val,by omega⟩
    have he : (⟨a+d-1-t.val,by omega⟩ : Fin (a+d)) = b := by
      apply Fin.ext
      simp only [t]
      omega
    change f (i,⟨a+d-1-t.val,_⟩) = 0 at e
    rw [he] at e
    exact e

theorem no_loss (S : Submodule (Fr k) (Coeff (Fr k) I a d)) :
    finrank k ((Trace.red S).map left) +
    finrank k (((Trace.red S) ⊓ ker left : Submodule k (Coeff k I a d)).map right) =
    finrank (Fr k) S := by
  have g := Projection.count right (Trace.red S ⊓ ker left : Submodule k (Coeff k I a d))
  rw [inf_assoc, disjoint.eq_bot, inf_bot_eq, finrank_bot, add_zero] at g
  rw [g, Projection.count, Trace.rank_red]

#print axioms shared
#print axioms no_loss
end
end Harborth.Even47.Limits
