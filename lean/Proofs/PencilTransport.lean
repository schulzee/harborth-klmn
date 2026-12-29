import PencilProjective
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def Meets (e d) := ¬ Separate e d ∨ D.wt e d ≠ 0

lemma chosen_zero {f : AltIndex (h a b c) → K} (hx : xp L D a b c f = 0)
    {e d} (hh : D.wt e d ≠ 0) (ch : PL.chosen (e,d)) : atPair L a b c f e d = 0 := by
  let u : Hits D := ⟨⟨(e,d),ch⟩,⟨0,Nat.pos_of_ne_zero hh⟩⟩
  obtain ⟨i,hi⟩ := (hitIdx D).surjective u
  have h := congrFun hx i
  change atPair L a b c f (ep D i).1 (ep D i).2 = 0 at h
  rw [ep,hi] at h
  exact h

lemma joint_iff : Joint L D a b c ↔ ∀ f, (∀ e d, Meets D e d → atPair L a b c f e d = 0) → f = 0 := by
  constructor
  · intro hp f hf
    apply hp f (fun e d h => hf e d (.inl h))
    funext i
    exact hf _ _ (.inr (Nat.ne_of_gt (Fin.pos (hitIdx D i).2)))
  · intro hp f hf hx
    apply hp f
    intro e d h
    rcases h with h|h
    · exact hf e d h
    have s := TripArc.Stars.sep h
    have ne : e ≠ d := fun eq => s.1 (congrArg (fun x => (ends x).1) eq)
    rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne ne) with x|x
    · exact chosen_zero L D hx h ⟨s,x⟩
    · have h' : D.wt d e ≠ 0 := by rw [D.wt_symm]; exact h
      rw [atPair,pair_symm]
      exact chosen_zero L D hx h' ⟨TripArc.Stars.sep h',x⟩

def induce (v : V i j k → V l m n) (hv : Function.Injective v)
    (col : ∀ x y, color x ≠ color y → color (v x) ≠ color (v y)) : Stars i j k where
  pos := D.pos ∘ v
  inj := D.inj.comp hv
  pieces x y := D.pieces (v x) (v y)
  rev _ _ h := D.rev _ _ (col _ _ h)
  path _ _ h := D.path _ _ (col _ _ h)
  regular _ _ _ _ h g a b c d := D.regular _ _ _ _ (col _ _ h) (col _ _ g)
    (hv.ne a) (hv.ne b) (hv.ne c) (hv.ne d)
  clean _ _ _ h g a := D.clean _ _ _ (col _ _ h) (col _ _ g) (hv.ne a)
  order x y := D.order (v x) (v y)
  distinct _ _ _ h g a := D.distinct _ _ _ (col _ _ h) (col _ _ g) (hv.ne a)
  spokes _ _ _ h g a := D.spokes _ _ _ (col _ _ h) (col _ _ g) (hv.ne a)

open Harborth.TripArc.Drawing in
theorem restrict_stars (x : Fin i ↪ Fin l) (y : Fin j ↪ Fin m) (z : Fin k ↪ Fin n) :
    ∃ D' : Stars i j k, ∀ e d, Meets D' e d → Meets D (edges x y z e) (edges x y z d) := by
  have col (v : V i j k) : color (vertices x y z v) = color v := by
    rcases v with _|(_|_) <;> rfl
  refine ⟨induce D (vertices x y z) (vertices x y z).injective
    (fun a b h => by rw [col,col]; exact h),?_⟩
  intro e d
  simp only [Meets,Stars.wt,Stars.pathOf,sep_map,ends_map,induce]
  exact id

theorem flip_stars (F : Flip l m n i j k)
    (hc : ∀ x y, color x ≠ color y → color (F.v x) ≠ color (F.v y)) :
    ∃ D' : Stars i j k, ∀ e d, Meets D' e d → Meets D (F.p e) (F.p d) := by
  refine ⟨induce D F.v F.v.injective hc,?_⟩
  intro e d
  simp only [Meets,Stars.wt,Stars.pathOf,F.separate,F.left,F.right,induce,
    D.rev _ _ (hc _ _ (edge_color e)),D.rev _ _ (hc _ _ (edge_color d))]
  simp [number]

#print axioms joint_iff
#print axioms flip_stars
end
end Harborth.BasePaper.Pencil
