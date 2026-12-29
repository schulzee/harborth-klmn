import PencilMeetCount
import PencilMeetPad
import PencilTransport

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon 
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c w : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def extras (a b c : ℕ) : (AltIndex (h a b c) → K) →ₗ[K] (Extra D → K) where
  toFun f i := atPair L a b c f i.1.val.1 i.1.val.2
  map_add' := by intros; funext; simp [atPair,pair_add]
  map_smul' := by intros; funext; simp [atPair,pair_smul]

lemma extra_chosen {f : AltIndex (h a b c) → K} (hx : xp L D a b c f = 0)
    (he : extras L D a b c f = 0) {e d} (h : Meet D e d) (ch : PL.chosen (e,d)) :
    atPair L a b c f e d = 0 := by
  by_cases hh : D.wt e d = 0
  · have pos : 0 < excess D e d := by simp [excess,h,hh]
    exact congrFun he ⟨⟨(e,d),ch⟩,⟨0,pos⟩⟩
  · exact chosen_zero L D hx hh ch

lemma all_meet {f : AltIndex (h a b c) → K} (hx : xp L D a b c f = 0)
    (he : extras L D a b c f = 0) (e d) (h : Meet D e d) : atPair L a b c f e d = 0 := by
  have s := h.1
  have ne : e ≠ d := fun eq => s.1 (congrArg (fun x => (ends x).1) eq)
  rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne ne) with x|x
  · exact extra_chosen L D hx he h ⟨s,x⟩
  · have h' : Meet D d e := ⟨⟨s.1.symm,s.2.2.1.symm,s.2.1.symm,s.2.2.2.symm⟩,
      by rw [number_symm]; exact h.2⟩
    rw [atPair,pair_symm]
    exact extra_chosen L D hx he h' ⟨h'.1,x⟩

variable [CharP K 2] [Infinite K]

theorem dataC_full
    (L : Nodes K (2*a+1) (2*b+1) (2*c+1))
    (D : TripArc.Stars (2*a+1) (2*b+1) (2*c+1)) (hw : D.cr + Fintype.card (Extra D) ≤ w)
    (kp : Joint L D a b c)
    (hs : ∀ v, LocalSym L D c c (cap a b c v) (cap a b c v) v)
    (hf : FacesFull L D a b c) :
    ∃ (W : CData K a b c w) (F : Type),
      Nonempty (∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val) := by
  let W := witness L D (a:=a) (b:=b) (c:=c) (A:=a) (B:=b) (C:=c)
    (by omega) (by omega) (by omega) kp kp (star_kernel L D hs)
  obtain ⟨F,hF⟩ := hf
  have h : D.cr ≤ w := by omega
  have hi : ∀ i, D.cr ≤ (extraIdx D hw i).val := fun _ => Nat.le_add_right _ _
  let W' := W.expand h (extraIdx D hw) (extras L D a b c) hi
  refine ⟨W',F,⟨fun v => Classical.choice ?_⟩⟩
  obtain ⟨z,hz,eq⟩ := v.property
  rw [← eq]
  obtain ⟨hy,hx⟩ := W'.bzero hz
  have h1 := W.tests_zero h _ hi (extras L D a b c) _ hx
  have h2 := W.extra_zero h _ hi (extras L D a b c) (extra_inj D hw) _ hx
  exact hF z (fun i => star_test L D i z hy)
    (all_meet L D (xq_ker L D a b c _ h1) h2)

#print axioms dataC_full
end
end Harborth.BasePaper.Pencil
