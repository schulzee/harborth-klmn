import EvenStageExchange

/-! Card 202, Lemma 3. Swapping axes reorders the two slots. Over
characteristic two both orders represent the same alternating basis vector. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Module
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}

def transposeAtom (w : Atom a d L) : Atom d a L :=
  ⟨if w.val.1.2 ≤ w.val.2.2 then (w.val.1.swap,w.val.2.swap)
   else (w.val.2.swap,w.val.1.swap),by
    have h := w.property
    dsimp [orig,caps] at h
    split <;> dsimp [orig,caps] <;> omega⟩

lemma twice_atom (w : Atom a d L) : transposeAtom (transposeAtom w) = w := by
  apply Subtype.ext
  have h := w.property.1
  dsimp [transposeAtom,Prod.swap]
  split_ifs <;> first | rfl | (simp only at *; omega)

def atomEquiv (a d L : ℕ) : Atom a d L ≃ Atom d a L :=
  ⟨transposeAtom,transposeAtom,twice_atom,twice_atom⟩

def dual (J : Coeff K a d L) : Coeff K d a L := fun w => J (transposeAtom w)

omit [Field K] in
lemma twice_dual (J : Coeff K a d L) : dual (dual J) = J := by
  funext i; rw [dual,dual,twice_atom]

lemma dual_eval [CharP K 2] (J : Coeff K a d L) (u s v y : K) :
    eval (dual J) s u y v = eval J u s v y := by
  unfold eval
  symm
  refine Fintype.sum_equiv (atomEquiv a d L) _ _ fun w => ?_
  change J w * _ = J (transposeAtom (transposeAtom w)) * alt (transposeAtom w) s u y v
  rw [twice_atom]
  simp only [alt,term,sub_eq_add_neg,CharTwo.neg_eq,transposeAtom]
  split <;> dsimp <;> ring

namespace Data
variable (D : Data K m n)

def transpose : Data K n m where
  x := D.u
  u := D.x
  hx := D.hu
  hu := D.hx
  bit i p j q := D.bit p i q j
  lift i p j q := D.lift p i q j

theorem transpose_key [CharP K 2] (J : Coeff K a d L) (r t k l : ℕ) :
    D.transpose.key (dual J) k l r t = D.key J r t k l := by
  simp only [transpose,key,moment,strip,Finset.mul_sum,dual_eval]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun p _ => ?_
  have sw {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] (f : ι → κ → τ → K) :
      (∑ i, ∑ j, ∑ t, f i j t) = ∑ t, ∑ i, ∑ j, f i j t := Finset.sum_comm_cycle
  rw [sw]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem dual_mem [CharP K 2] {J : Coeff K a d L} (h : J ∈ D.space a d L 0) :
    dual J ∈ D.transpose.space d a L 0 := by
  constructor
  · intro i p j q hi hp e
    rw [transpose,dual_eval]
    exact h.1 p i q j hp hi e
  · intro c hc k l r t hk hl hr ht
    rw [D.transpose_key]
    exact h.2 c hc r t k l hr ht hk hl

def symmetry [CharP K 2] (a d L : ℕ) :
    D.space a d L 0 ≃ₗ[K] D.transpose.space d a L 0 where
  toFun J := ⟨dual J.val,D.dual_mem J.property⟩
  invFun J := ⟨dual J.val,D.transpose.dual_mem J.property⟩
  left_inv J := Subtype.ext (twice_dual J.val)
  right_inv J := Subtype.ext (twice_dual J.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension_symmetry [CharP K 2] (a d L : ℕ) :
    finrank K (D.space a d L 0) = finrank K (D.transpose.space d a L 0) :=
  (D.symmetry a d L).finrank_eq

#print axioms dimension_symmetry
end Data
end
end Harborth.EvenStage

