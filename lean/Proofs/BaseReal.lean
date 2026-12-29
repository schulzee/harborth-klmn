import HarborthTwo
import BaseFamilies

namespace Harborth.BasePaper
open Harborth.MainConjecture Harborth.Upper Harborth.Ribbon Harborth.Ribbon.Straight
open scoped Classical
noncomputable section

/-- Good regular polygonal drawings. Store both orientations; the second
list is the reverse of the first. Stars have a strict linear order after
a cut. There are no restrictions on nonedges. -/
structure PL (l m n : ℕ) where
  pos : Place l m n
  inj : Function.Injective pos
  pieces : V l m n → V l m n → List Segment
  rev : ∀ a b, color a ≠ color b → pieces b a = (pieces a b).reverse
  path : ∀ a b, color a ≠ color b → Walk (pos a) (pos b) (pieces a b)
  simple : ∀ a b, color a ≠ color b → Simple (pieces a b)
  regular : ∀ a b c d, color a ≠ color b → color c ≠ color d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ s ∈ pieces a b, ∀ t ∈ pieces c d, Segment.Separate s t
  once : ∀ a b c d, color a ≠ color b → color c ≠ color d →
    number (pieces a b) (pieces c d) ≤ 1
  clean : ∀ a b c, color a ≠ color b → color a ≠ color c →
    number (pieces a b) (pieces a c) = 0
  order : V l m n → V l m n → ℕ ×ₗ ℝ
  distinct : ∀ a b c, color a ≠ color b → color a ≠ color c → b ≠ c → order a b ≠ order a c
  spokes : ∀ a b c, color a ≠ color b → color a ≠ color c → b ≠ c →
    Pair (pieces a b) (pieces a c) (decide (order a b < order a c))

namespace PL
variable {l m n : ℕ}
def pathOf (P : PL l m n) (e : Edge l m n) := P.pieces (ends e).1 (ends e).2
def wt (P : PL l m n) (e d : Edge l m n) := number (P.pathOf e) (P.pathOf d)
def cr (P : PL l m n) := (∑ e, ∑ d, P.wt e d) / 2

theorem reverseLeft (s t : List Segment) : number s.reverse t = number s t := by
  simp [number]
theorem reverseRight (s t : List Segment) : number s t.reverse = number s t := by
  rw [number_symm,reverseLeft,number_symm]

theorem support (P : PL l m n) {a b c d} (x : color a ≠ color b) (y : color c ≠ color d)
    (h : number (P.pieces a b) (P.pieces c d) ≠ 0) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl; exact h (P.clean _ _ _ x y)
  · rintro rfl; rw [P.rev _ _ y.symm, reverseRight] at h; exact h (P.clean _ _ _ x y.symm)
  · rintro rfl; rw [P.rev _ _ x.symm, reverseLeft] at h; exact h (P.clean _ _ _ x.symm y)
  · rintro rfl
    rw [P.rev _ _ x.symm, reverseLeft, P.rev _ _ y.symm, reverseRight] at h
    exact h (P.clean _ _ _ x.symm y.symm)

theorem sep (P : PL l m n) {e d} (h : P.wt e d ≠ 0) : Upper.Separate e d :=
  P.support (edge_color e) (edge_color d) h

variable {f : Place l m n} (hf : Valid f) (hx : Function.Injective fun i => (f i).1)

def ofStraight : PL l m n where
  pos := f
  inj := hf.1
  pieces := fun a b => [seg (f a) (f b)]
  rev := by
    intro a b h
    simp [flip (hx.ne (fun e => h (congrArg color e)))]
  path := fun _ _ h => walk (hx.ne (fun e => h (congrArg color e)))
  simple := fun _ _ _ => .single _
  regular := by
    intro a b c d x y i j k t s hs r hr
    simp only [List.mem_singleton] at hs hr
    subst s r
    exact separated (hx.ne (fun e => x (congrArg color e))) (hx.ne (fun e => y (congrArg color e)))
      (hx.ne i) (hx.ne j) (hx.ne k) (hx.ne t)
      (hf.2 _ _ _ x i.symm k.symm) (hf.2 _ _ _ x j.symm t.symm)
      (hf.2 _ _ _ y i j) (hf.2 _ _ _ y k t)
  once := by
    intros
    rw [number_singleton_eq]
    split <;> omega
  clean := by
    intro a b c x y
    have ha := endpoints (hx.ne (fun e => x (congrArg color e)))
    have hb := endpoints (hx.ne (fun e => y (congrArg color e)))
    have no : ¬ Segment.Proper (seg (f a) (f b)) (seg (f a) (f c)) :=
      Two.GridModel.Polygonal.no_common (p := f a) (by tauto) (by tauto)
    simp [number,no]
  order := fun a b => key (f a) (f b)
  distinct := fun _ _ _ x y z => key_ne (hx.ne (fun e => x (congrArg color e)))
    (hx.ne (fun e => y (congrArg color e))) (hx.ne z)
    (hf.2 _ _ _ x (fun e => y (congrArg color e.symm)) z.symm)
  spokes := fun _ _ _ x y z => shared (hx.ne (fun e => x (congrArg color e)))
    (hx.ne (fun e => y (congrArg color e))) (hx.ne z)
    (hf.2 _ _ _ x (fun e => y (congrArg color e.symm)) z.symm)

theorem straight_count : (ofStraight hf hx).cr = crossings f := by
  unfold cr crossings
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases s : Upper.Separate e d
  · obtain ⟨i,j,k,t⟩ := s
    have x := edge_color e
    have y := edge_color d
    have eq := cross_iff (hx.ne (fun z => x (congrArg color z))) (hx.ne (fun z => y (congrArg color z)))
      (hx.ne i) (hx.ne j) (hx.ne k) (hx.ne t)
      (hf.2 _ _ _ x i.symm k.symm) (hf.2 _ _ _ x j.symm t.symm)
      (hf.2 _ _ _ y i j) (hf.2 _ _ _ y k t)
    simp only [wt,pathOf,ofStraight,number_singleton_eq,eq,intersects_iff hf,Upper.segment]
  · rw [if_neg (show ¬ Intersects f e d from fun h => s h.1)]
    exact by_contra fun h => s ((ofStraight hf hx).sep h)

end PL

def Good (l m n w : ℕ) := ∃ P : PL l m n, P.cr = w
def ordinary (l m n : ℕ) := sInf {w | Good l m n w}

theorem drawings : Chain.Drawings Good ordinary rectilinear where
  normalize := by
    intro l m n _ _ _
    have ex : {w | Good l m n w}.Nonempty := by
      obtain ⟨f,h,_,x,_⟩ := witnessX l m n
      exact ⟨_, PL.ofStraight h x, rfl⟩
    exact ⟨_,Nat.sInf_mem ex,le_rfl⟩
  inclusion := by
    intro l m n _ _ _
    have ex : {k | ∃ f : Place l m n, Valid f ∧ General f ∧ crossings f = k}.Nonempty :=
      ⟨_,witness l m n⟩
    obtain ⟨f,h,_,eq⟩ := Nat.sInf_mem ex
    obtain ⟨g,v,_,x,u⟩ := perturbCrossings h
    exact Nat.sInf_le (show Good l m n (rectilinear l m n) from
      ⟨PL.ofStraight v x,(PL.straight_count v x).trans (u.trans eq)⟩)
  upper := fun _ _ _ => rectilinear_le _ _ _

#print axioms drawings
end
end Harborth.BasePaper
