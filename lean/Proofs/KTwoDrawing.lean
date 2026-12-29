import KTwoStraight
namespace Harborth.Ribbon.Straight
open Segment
noncomputable section
variable {p q r : Point}
theorem joint (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1)
    (a : Upper.det p q r ≠ 0) : Joint (seg p q) (seg p r) (decide (key p q < key p r)) := by
  have hs : (seg p q).slope ≠ (seg p r).slope := by
    simpa [seg,hpq,hpr] using slope_ne hpq hpr a
  rcases hpq.lt_or_gt with u|u <;> rcases hpr.lt_or_gt with v|v
  · have h := Joint.right ((forward u).1.trans (forward v).1.symm)
      (by simp [seg,hpq,hpr,max_eq_right u.le,max_eq_right v.le,hqr]) hs
    simpa [key,Prod.Lex.toLex_lt_toLex,u,v,seg,hpq,hpr] using h
  · have h := Joint.first ((forward u).1.trans (backward v).1.symm)
    simpa [key,Prod.Lex.toLex_lt_toLex,u,v.not_gt] using h
  · have h := Joint.second ((backward u).1.trans (forward v).1.symm)
    simpa [key,Prod.Lex.toLex_lt_toLex,u.not_gt,v] using h
  · have h := Joint.left ((backward u).1.trans (backward v).1.symm)
      (by simp [seg,hpq,hpr,min_eq_right u.le,min_eq_right v.le,hqr]) hs
    simpa [key,Prod.Lex.toLex_lt_toLex,u.not_gt,v.not_gt,seg,hpq,hpr] using h


end
end Harborth.Ribbon.Straight
namespace Harborth.Two.GridModel
open Harborth.Ribbon Harborth.Upper Harborth.Two.Support Harborth.Ribbon.Straight
open scoped Classical
noncomputable section
variable {m n : ℕ}

/-- A real polygonal drawing. An edge consists of its first segment and
    a possibly empty polygonal tail. Special cells do not represent edges.
    Independent edges may intersect any number of times. Only the B stars
    need disjoint interiors for the lower bound. -/
structure Polygonal (m n : ℕ) where
  pos : Place 2 m n
  inj : Function.Injective pos
  bend : Cell m n → Ribbon.Point
  tail : Cell m n → List Segment
  span : ∀ e, live (lab m n) e → (pos (src e)).1 ≠ (bend e).1
  path : ∀ e, live (lab m n) e → Walk (bend e) (pos (dst e)) (tail e)
  independent : ∀ e d, Free (lab m n) e d →
    ∀ s ∈ seg (pos (src e)) (bend e) :: tail e,
    ∀ t ∈ seg (pos (src d)) (bend d) :: tail d, Segment.Separate s t
  distinct : ∀ (i : Fin m) (j k : Row n), j ≠ k →
    (bend (ordinary i,j)).1 ≠ (bend (ordinary i,k)).1
  rays : ∀ (i : Fin m) (j k : Row n), j ≠ k →
    det (pos (source (ordinary i))) (bend (ordinary i,j)) (bend (ordinary i,k)) ≠ 0
  clear : ∀ (i : Fin m) (j k : Row n), j ≠ k →
    Apart (tail (ordinary i,j))
      (seg (pos (source (ordinary i))) (bend (ordinary i,k)) :: tail (ordinary i,k))

namespace Polygonal
variable (P : Polygonal m n)
def pieces (e : Cell m n) := seg (P.pos (src e)) (P.bend e) :: P.tail e

def crossings : ℕ :=
  (∑ e, ∑ d, if Free (lab m n) e d then number (P.pieces e) (P.pieces d) else 0) / 2

theorem order_exists (i : Fin m) : ∃ σ : Equiv.Perm (Row n), ∀ j k, j ≠ k →
    Pair (P.pieces (ordinary i,j)) (P.pieces (ordinary i,k))
      (decide (σ.symm j < σ.symm k)) := by
  let a := P.pos (source (ordinary i))
  let b (j : Row n) := P.bend (ordinary i,j)
  have ne (j) : a.1 ≠ (b j).1 := P.span _ (ordinary_live i j)
  have inj : Function.Injective (fun j => key a (b j)) := by
    intro j k e
    by_contra h
    exact key_ne (ne j) (ne k) (P.distinct i j k h) (P.rays i j k h) e
  obtain ⟨σ,hs⟩ := sortKey _ inj
  refine ⟨σ,fun j k h => ?_⟩
  rw [show decide (σ.symm j < σ.symm k) = decide (key a (b j) < key a (b k)) from
    decide_eq_decide.mpr (hs j k)]
  refine Pair.meet (as := []) (cs := []) (bs := P.tail (ordinary i,j))
    (ds := P.tail (ordinary i,k)) (.inl (joint (ne j) (ne k) (P.distinct i j k h)
      (P.rays i j k h))) (P.clear i j k h) ?_
  intro s hs t ht
  rw [List.mem_singleton] at hs
  subst s
  exact (P.clear i k j h.symm t ht _ (List.mem_cons_self ..)).symm

theorem lower (hm : 0 < m) (hn : 0 < n) :
    Harborth.MainConjecture.H 2 m n ≤ P.crossings := by
  choose perm h using P.order_exists
  let D : Drawing m n := ⟨P.pos, P.inj, P.pieces, fun e a =>
    Walk.cons (endpoints (P.span e a)) (P.path e a), P.independent, perm, h⟩
  exact D.lower hm hn

def straight {f : Place 2 m n} (hf : Valid f)
    (hx : Function.Injective fun i => (f i).1) : Polygonal m n where
  pos := f
  inj := hf.1
  bend := fun e => f (dst e)
  tail := fun _ => []
  span := fun _ h => span_ne hx h
  path := fun _ _ => .nil _
  independent := by
    intro e d h s hs t ht
    simp only [List.mem_singleton] at hs ht
    subst s t
    exact (lines hf hx h).1
  distinct := fun _ _ _ h => hx.ne (target_inj.ne h)
  rays := fun i j k h => hf.2 _ _ _ (edge_color (ordinary_live i j))
    (fun eq => edge_color (ordinary_live i k) (congrArg color eq.symm))
    (target_inj.ne h.symm)
  clear := by simp [Apart]

theorem straight_count {f : Place 2 m n} (hf : Valid f)
    (hx : Function.Injective fun i => (f i).1) :
    (straight hf hx).crossings = Upper.crossings f := by
  obtain ⟨D,h,_,hp⟩ := realize hf hx
  have q : (straight hf hx).pieces = D.pieces := funext (fun e => (hp e).symm)
  rw [crossings,q,show (∑ e, ∑ d, if Free (lab m n) e d then
    number (D.pieces e) (D.pieces d) else 0) = D.total from rfl,h,crossings_eq hf]
  omega

theorem no_common {s t : Segment} {p : Ribbon.Point}
    (hs : s.left = p ∨ s.right = p) (ht : t.left = p ∨ t.right = p) :
    ¬ Segment.Proper s t := by
  have endpt (u : Segment) (h : u.left = p ∨ u.right = p) :
      u.y p.1 = p.2 ∧ (u.l = p.1 ∨ u.r = p.1) := by
    rcases h with h|h <;> rw [← h] <;> simp [Segment.left,Segment.right]
  obtain ⟨a,b⟩ := endpt s hs
  obtain ⟨c,_⟩ := endpt t ht
  rintro ⟨x,hx,_,e,ne⟩
  have nx : x ≠ p.1 := by rcases b with b|b <;> linarith [hx.1,hx.2]
  have z : (s.slope - t.slope) * (x - p.1) = 0 := by
    unfold Segment.y at a c e
    linear_combination e - a + c
  exact mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr nx) z

/-- Count transverse intersections over all live edge pairs, including
    adjacent edges. Each pair occurs in both directions. -/
def allCrossings : ℕ :=
  (∑ e, ∑ d, if live (lab m n) e ∧ live (lab m n) d then
    number (P.pieces e) (P.pieces d) else 0) / 2

theorem lower_all (hm : 0 < m) (hn : 0 < n) :
    Harborth.MainConjecture.H 2 m n ≤ P.allCrossings := by
  apply (P.lower hm hn).trans
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  by_cases h : Free (lab m n) e d
  · rw [if_pos h,if_pos (show live (lab m n) e ∧ live (lab m n) d from
      ⟨h.2.2.1,h.2.2.2.1⟩)]
  · rw [if_neg h]; exact Nat.zero_le _

def Good : Prop := ∀ e d, live (lab m n) e → live (lab m n) d →
  number (P.pieces e) (P.pieces d) ≤ if Free (lab m n) e d then 1 else 0

theorem good_count (h : P.Good) : P.allCrossings = P.crossings := by
  unfold allCrossings crossings
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases a : Free (lab m n) e d
  · rw [if_pos a,if_pos (show live (lab m n) e ∧ live (lab m n) d from
      ⟨a.2.2.1,a.2.2.2.1⟩)]
  · rw [if_neg a]; split
    · next hd => simpa [a] using h e d hd.1 hd.2
    · rfl

theorem adjacent {e d : Cell m n} (a : live (lab m n) e) (b : live (lab m n) d)
    (h : ¬ Free (lab m n) e d) :
    src e = src d ∨ dst e = dst d ∨ src e = dst d ∨ src d = dst e := by
  by_cases i : e.1 = d.1
  · exact .inl (congrArg source i)
  by_cases j : e.2 = d.2
  · exact .inr (.inl (congrArg target j))
  have mix : Mixed (lab m n) e d := by_contra fun z => h ⟨i,j,a,b,z⟩
  simp only [Mixed, lab, labels] at mix
  rcases mix with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    simp [src,dst,u,v]

theorem good_straight {f : Place 2 m n} (hf : Valid f)
    (hx : Function.Injective fun i => (f i).1) : (straight hf hx).Good := by
  intro e d a b
  change number [line f e] [line f d] ≤ _
  by_cases h : Free (lab m n) e d
  · rw [if_pos h, number_singleton_eq]; split <;> omega
  rw [if_neg h]
  have ends' (g : Cell m n) (u : live (lab m n) g) :
      ((line f g).left = f (src g) ∨ (line f g).right = f (src g)) ∧
      ((line f g).left = f (dst g) ∨ (line f g).right = f (dst g)) := by
    unfold line
    have := endpoints (span_ne hx u)
    tauto
  obtain ⟨i,j⟩ := ends' e a
  obtain ⟨k,l⟩ := ends' d b
  have z : ¬ Segment.Proper (line f e) (line f d) := by
    rcases adjacent a b h with t|t|t|t
    · rw [t] at i; exact no_common i k
    · rw [t] at j; exact no_common j l
    · rw [t] at i; exact no_common i l
    · rw [t] at k; exact no_common j k
  simp [number,z]

#print axioms lower_all
#print axioms good_straight
end Polygonal
end
end Harborth.Two.GridModel
