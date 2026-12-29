import KTwoPL
import KTwoCount
import RibbonStraight
import UpperSweep

namespace Harborth.Two.GridModel
open Harborth.Ribbon Harborth.Upper Harborth.Two.Support Harborth.Ribbon.Straight
open scoped Classical
noncomputable section
variable {m n : ℕ}

theorem casesRow (i : Row m) : i = 0 ∨ i = 1 ∨ ∃ k : Fin m, i = ordinary k := by
  cases i using Fin.cases with
  | zero => exact .inl rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => exact .inr (.inl rfl)
    | succ k => exact .inr (.inr ⟨k,rfl⟩)

@[simp] theorem s0 : source (m := m) (n := n) 0 = .inl 0 := rfl
@[simp] theorem s1 : source (m := m) (n := n) 1 = .inl 1 := rfl
@[simp] theorem t0 : target (m := m) (n := n) 0 = .inl 0 := rfl
@[simp] theorem t1 : target (m := m) (n := n) 1 = .inl 1 := rfl

theorem source_inj : Function.Injective (@source m n) := by
  intro i j
  rcases casesRow i with rfl|rfl|⟨a,rfl⟩ <;> rcases casesRow j with rfl|rfl|⟨b,rfl⟩ <;>
    simp [ord_inj.eq_iff]

theorem target_inj : Function.Injective (@target m n) := by
  intro i j
  rcases casesRow i with rfl|rfl|⟨a,rfl⟩ <;> rcases casesRow j with rfl|rfl|⟨b,rfl⟩ <;>
    simp [ord_inj.eq_iff]

theorem meet_vertex (i : Row m) (j : Row n) :
    source (n := n) i = target j → (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
  rcases casesRow i with rfl|rfl|⟨a,rfl⟩ <;> rcases casesRow j with rfl|rfl|⟨b,rfl⟩ <;>
    simp

theorem edge_color {e : Cell m n} (h : live (lab m n) e) :
    color (src e) ≠ color (dst e) := by
  obtain ⟨i,j⟩ := e
  rcases casesRow i with rfl|rfl|⟨a,rfl⟩ <;> rcases casesRow j with rfl|rfl|⟨b,rfl⟩ <;>
    simp [live,lab,labels,src,dst,color] at *


theorem free_endpoints {e d : Cell m n} (h : Free (lab m n) e d) :
    src e ≠ src d ∧ src e ≠ dst d ∧ dst e ≠ src d ∧ dst e ≠ dst d := by
  refine ⟨source_inj.ne h.1, ?_, ?_, target_inj.ne h.2.1⟩
  · intro eq
    apply h.2.2.2.2
    rcases meet_vertex e.1 d.2 eq with a|a
    · exact .inl a
    · exact .inr (.inr (.inl a))
  · intro eq
    apply h.2.2.2.2
    rcases meet_vertex d.1 e.2 eq.symm with a|a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inr a))

theorem sortKey {α : Type} [LinearOrder α] (f : Row n → α) (inj : Function.Injective f) :
    ∃ σ : Equiv.Perm (Row n), ∀ j k, σ.symm j < σ.symm k ↔ f j < f k := by
  let e := Equiv.ofInjective f inj
  let o := Fintype.orderIsoFinOfCardEq (Set.range f) (k := n+2)
    (by rw [← Fintype.card_congr e]; exact Fintype.card_fin _)
  refine ⟨o.toEquiv.trans e.symm,fun j k => ?_⟩
  change o.symm (e j) < o.symm (e k) ↔ _
  rw [o.symm.lt_iff_lt]
  rfl

variable {f : Place 2 m n} (hf : Valid f) (hx : Function.Injective fun i => (f i).1)
def line (f : Place 2 m n) (e : Cell m n) := seg (f (src e)) (f (dst e))

include hx in
theorem span_ne {e : Cell m n} (a : live (lab m n) e) : (f (src e)).1 ≠ (f (dst e)).1 :=
  hx.ne (fun h => edge_color a (congrArg color h))

include hf hx in
theorem lines {e d : Cell m n} (h : Free (lab m n) e d) :
    Segment.Separate (line f e) (line f d) ∧
    (Segment.Cross (line f e) (line f d) ↔ Upper.Cross (f (src e)) (f (dst e)) (f (src d)) (f (dst d))) := by
  obtain ⟨a,b,c,k⟩ := free_endpoints h
  have i := edge_color h.2.2.1
  have j := edge_color h.2.2.2.1
  constructor
  · exact separated (span_ne hx h.2.2.1) (span_ne hx h.2.2.2.1)
      (hx.ne a) (hx.ne b) (hx.ne c) (hx.ne k)
      (hf.2 _ _ _ i a.symm c.symm) (hf.2 _ _ _ i b.symm k.symm)
      (hf.2 _ _ _ j a b) (hf.2 _ _ _ j c k)
  · exact cross_iff (span_ne hx h.2.2.1) (span_ne hx h.2.2.2.1)
      (hx.ne a) (hx.ne b) (hx.ne c) (hx.ne k)
      (hf.2 _ _ _ i a.symm c.symm) (hf.2 _ _ _ i b.symm k.symm)
      (hf.2 _ _ _ j a b) (hf.2 _ _ _ j c k)

theorem ordinary_live (i : Fin m) (j : Row n) : live (lab m n) (ordinary i,j) := by
  simp [live,(ord_a (n := n) i).symm,(ord_b (n := n) i).symm]

include hf hx in
theorem sortSpokes (i : Fin m) : ∃ σ : Equiv.Perm (Row n), ∀ j k, j ≠ k →
    Pair [line f (ordinary i,j)] [line f (ordinary i,k)]
      (decide (σ.symm j < σ.symm k)) := by
  let g (j : Row n) := key (f (source (ordinary i))) (f (target j))
  have diff (j k : Row n) (h : j ≠ k) :
      det (f (source (ordinary i))) (f (target j)) (f (target k)) ≠ 0 :=
    hf.2 _ _ _ (edge_color (ordinary_live i j))
      (fun eq => edge_color (ordinary_live i k) (congrArg color eq.symm))
      (target_inj.ne h.symm)
  have ginj : Function.Injective g := by
    intro j k eq
    by_contra ne
    exact key_ne (p := f (source (ordinary i))) (q := f (target j)) (r := f (target k)) (span_ne hx (ordinary_live i j)) (span_ne hx (ordinary_live i k))
      (hx.ne (target_inj.ne ne)) (diff j k ne) eq
  obtain ⟨σ,hσ⟩ := sortKey g ginj
  refine ⟨σ,fun j k h => ?_⟩
  rw [show decide (σ.symm j < σ.symm k) = decide (g j < g k) from decide_eq_decide.mpr (hσ j k)]
  exact shared (span_ne hx (ordinary_live i j)) (span_ne hx (ordinary_live i k))
    (hx.ne (target_inj.ne h)) (diff j k h)

include hf hx in
theorem realize : ∃ P : Drawing m n, P.total = 2 * count f ∧ P.pos = f ∧
    ∀ e, P.pieces e = [line f e] := by
  choose σ hσ using sortSpokes hf hx
  let P : Drawing m n := {
    pos := f
    injective := hf.1
    pieces := fun e => [line f e]
    path := fun _ h => walk (span_ne hx h)
    regular := by
      intro e d h s hs t ht
      simp only [List.mem_singleton] at hs ht
      subst s t
      exact (lines hf hx h).1
    rotation := σ
    spokes := hσ }
  refine ⟨P,?_,rfl,fun _ => rfl⟩
  rw [← ordered_count nodes nodes node_inj node_inj f]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  change (if Free (lab m n) e d then number [line f e] [line f d] else 0) = _
  change _ = if Free (lab m n) e d then bit (f (src e)) (f (dst e)) (f (src d)) (f (dst d)) else 0
  by_cases h : Free (lab m n) e d
  · rw [if_pos h, if_pos h,number_singleton_eq]
    simp only [(lines hf hx h).2,bit]
  · rw [if_neg h,if_neg h]

#print axioms realize
end
end Harborth.Two.GridModel
