import PencilA

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

def switch (M : Fin l → Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Edge l m n → Edge l m n
  | .inl (i,j) => starA i (M i (.inl j))
  | .inr (.inl (j,k)) => .inr (.inl (j,k))
  | .inr (.inr (k,i)) => starA i (M i (.inr k))

lemma switch_star (M : Fin l → Fin m ⊕ Fin n → Fin m ⊕ Fin n) (i) (p) :
    switch M (starA i p) = starA i (M i p) := by cases p <;> rfl

lemma switch_inv (M : Fin l → Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (hM : ∀ i, Function.Involutive (M i)) : Function.Involutive (switch M) := by
  rintro (⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩))
  · rw [switch,switch_star,hM i]; rfl
  · rfl
  · rw [switch,switch_star,hM i]; rfl

lemma starA_inj (i : Fin l) : Function.Injective (@starA l m n i) := by
  rintro (j|k) (j'|k') <;> simp [starA]

def acIdx (l m n : ℕ) (p : Fin n × Fin l) : Fin (edgeN l m n) :=
  (edgeIdx l m n).symm (.inr (.inr p))

def mateIdx (M : Fin l → Fin m ⊕ Fin n → Fin m ⊕ Fin n) (i : Fin (edgeN l m n)) :=
  (edgeIdx l m n).symm (switch M (edgeIdx l m n i))

def opposite (W : Submodule K (Vec K (edgeN l m n))) (hn : n = 2*(c+1))
    (M : Fin l → Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (inv : ∀ i, Function.Involutive (M i)) (free : ∀ i p, p ≠ M i p)
    (zero : ∀ v : W, ∀ j e, incident (.inr (.inl j)) e → v.val ((edgeIdx l m n).symm e) = 0)
    (same : ∀ v : W, ∀ i p, v.val ((edgeIdx l m n).symm (starA i p)) =
      v.val ((edgeIdx l m n).symm (starA i (M i p)))) : Opposite W (l*(c+1)) where
  S := Finset.univ.image (acIdx l m n)
  size := by
    have inj : Function.Injective (acIdx l m n) := by
      intro x y eq
      simpa [acIdx] using eq
    rw [Finset.card_image_of_injective _ inj]
    simp [hn]; ring
  mate := mateIdx M
  inv := by
    intro i
    simp [mateIdx,switch_inv M inv _]
  free := by
    intro i hi
    obtain ⟨⟨k,j⟩,_,rfl⟩ := Finset.mem_image.mp hi
    simp only [mateIdx,acIdx,Equiv.apply_symm_apply,switch]
    exact (edgeIdx l m n).symm.injective.ne ((starA_inj j).ne (free j (.inr k)))
  zero := by
    intro v i hi
    obtain ⟨e,rfl⟩ := (edgeIdx l m n).symm.surjective i
    rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩)
    · exact zero v j _ (.inr rfl)
    · exact zero v j _ (.inl rfl)
    · exact False.elim (hi (Finset.mem_image.mpr ⟨(k,i),Finset.mem_univ _,rfl⟩))
  same := by
    intro v i hi
    obtain ⟨⟨k,j⟩,_,rfl⟩ := Finset.mem_image.mp hi
    simp only [mateIdx,acIdx,Equiv.apply_symm_apply,switch]
    exact same v j (.inr k)
#print axioms opposite
end
end Harborth.BasePaper.Pencil
