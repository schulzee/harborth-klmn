import TripDeleteBase

/-!
# Permutations of the parts in a continuous drawing

The edges have the cyclic orientations AB, BC, CA. Either transposition
reverses all orientations, so we also reverse every path parameter. This
preserves the traces and bijects all ordered pairs of independent edges.
-/
namespace Harborth.TripArc
open Harborth.Upper
open scoped Classical
noncomputable section
variable {l m n a b c : ℕ}

/-- A reversal of the vertex and edge labels, read from new to old. -/
structure Flip (l m n a b c : ℕ) where
  v : V a b c ≃ V l m n
  p : Edge a b c ≃ Edge l m n
  left : ∀ e, (ends (p e)).1 = v (ends e).2
  right : ∀ e, (ends (p e)).2 = v (ends e).1

namespace Flip
variable (F : Flip l m n a b c) (D : Drawing l m n)

lemma separate (e d : Edge a b c) : Separate (F.p e) (F.p d) ↔ Separate e d := by
  simp only [Separate,F.left,F.right,ne_eq,Equiv.apply_eq_iff_eq]
  tauto

lemma trace (e : Edge a b c) :
    Set.range (D.arc (F.p e) ∘ unitInterval.symm) = Set.range (D.arc (F.p e)) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨unitInterval.symm t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨unitInterval.symm t,by rw [Function.comp_apply,unitInterval.symm_symm]⟩

def pull : Drawing a b c where
  pos := D.pos ∘ F.v
  inj := D.inj.comp F.v.injective
  arc := fun e => D.arc (F.p e) ∘ unitInterval.symm
  cont := fun e => (D.cont _).comp unitInterval.continuous_symm
  simple := fun e => (D.simple _).comp unitInterval.symm_bijective.injective
  start := by intro e; rw [Function.comp_apply,unitInterval.symm_zero,D.finish,F.right]; rfl
  finish := by intro e; rw [Function.comp_apply,unitInterval.symm_one,D.start,F.left]; rfl
  noVertex := by
    intro e u h₁ h₂
    rw [F.trace]
    exact D.noVertex _ _ (by rw [F.left]; exact F.v.injective.ne h₂)
      (by rw [F.right]; exact F.v.injective.ne h₁)
  incident := by
    intro e d ne h z
    rw [F.trace,F.trace]
    intro x y
    have u := D.incident _ _ (F.p.injective.ne ne) (mt (F.separate e d).mp h) z x y
    rw [F.left,F.right] at u
    exact u.symm
  once := by
    intro e d h
    rw [F.trace,F.trace]
    exact D.once _ _ ((F.separate _ _).mpr h)
  noTriple := by
    intro e d g h₁ h₂ h₃ z
    rw [F.trace,F.trace,F.trace]
    exact D.noTriple _ _ _ ((F.separate _ _).mpr h₁) ((F.separate _ _).mpr h₂)
      ((F.separate _ _).mpr h₃) z

lemma hits_pull (e d : Edge a b c) :
    hits (F.pull D) e d ↔ hits D (F.p e) (F.p d) := by
  simp only [hits,pull,F.trace,F.separate]

theorem count_pull : count (F.pull D) = count D := by
  unfold count
  congr 1
  refine Fintype.sum_equiv F.p _ _ fun i => Fintype.sum_equiv F.p _ _ fun j => ?_
  simp only [F.hits_pull]

end Flip

def swapV : V m l n → V l m n
  | .inl j => .inr (.inl j)
  | .inr (.inl i) => .inl i
  | .inr (.inr k) => .inr (.inr k)

def swapE : Edge m l n → Edge l m n
  | .inl (j,i) => .inl (i,j)
  | .inr (.inl (i,k)) => .inr (.inr (k,i))
  | .inr (.inr (k,j)) => .inr (.inl (j,k))

def revV : V n m l → V l m n
  | .inl k => .inr (.inr k)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr i) => .inl i

def revE : Edge n m l → Edge l m n
  | .inl (k,j) => .inr (.inl (j,k))
  | .inr (.inl (j,i)) => .inl (i,j)
  | .inr (.inr (i,k)) => .inr (.inr (k,i))

def swapFlip (l m n : ℕ) : Flip l m n m l n where
  v := ⟨swapV,swapV,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  p := ⟨swapE,swapE,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  left := by rintro (i|j|k) <;> rfl
  right := by rintro (i|j|k) <;> rfl

def revFlip (l m n : ℕ) : Flip l m n n m l where
  v := ⟨revV,revV,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  p := ⟨revE,revE,by rintro (i|j|k) <;> rfl,by rintro (i|j|k) <;> rfl⟩
  left := by rintro (i|j|k) <;> rfl
  right := by rintro (i|j|k) <;> rfl

theorem swap {w : ℕ} (h : Good l m n w) : Good m l n w := by
  obtain ⟨D,rfl⟩ := h
  exact ⟨_,(swapFlip l m n).count_pull D⟩

theorem rev {w : ℕ} (h : Good l m n w) : Good n m l w := by
  obtain ⟨D,rfl⟩ := h
  exact ⟨_,(revFlip l m n).count_pull D⟩

theorem cr_swap (l m n : ℕ) : cr l m n = cr m l n := by
  unfold cr
  congr 1
  exact Set.ext fun _ => ⟨swap,swap⟩

theorem cr_rev (l m n : ℕ) : cr l m n = cr n m l := by
  unfold cr
  congr 1
  exact Set.ext fun _ => ⟨rev,rev⟩

#print axioms swap
#print axioms rev
#print axioms cr_swap
#print axioms cr_rev
end
end Harborth.TripArc
