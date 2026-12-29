import TripStarsSeparate
import TripStarsApprox

namespace Harborth.TripArc.Dart
open Harborth.Ribbon Harborth.Ribbon.Straight
noncomputable section
variable {l m n N : ℕ} {D : Drawing l m n} (M : Mesh D N)

lemma walk_add {a b c : Point} {s t} (x : Walk a b s) (y : Walk b c t) :
    Walk a c (s ++ t) := by
  induction x with
  | nil => exact y
  | cons h _ ih => exact .cons h (ih y)

lemma walk_rev {a b : Point} {s} (x : Walk a b s) : Walk b a s.reverse := by
  induction x with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.reverse_cons]
    exact walk_add ih (.cons (h.elim (fun z => Or.inr z.symm) (fun z => Or.inl z.symm)) (.nil _))

def pos (v : Upper.V l m n) := M.q (.inl (.inl v))
def bend (e : H l m n) := M.q (idx e 0)
def tail (e : H l m n) := Arc.chain (fun i : Fin (N+1) => M.q (idx e i))
def front (e : H l m n) := seg (pos M (src e)) (bend M e)
def ray (e : H l m n) := front M e :: tail M e
def rest (e : H l m n) := tail M e ++ (ray M (flip e)).reverse
def whole (e : H l m n) := ray M e ++ (ray M (flip e)).reverse

theorem rev (e : H l m n) : whole M (flip e) = (whole M e).reverse := by
  simp only [whole,flip_flip,List.reverse_append,List.reverse_reverse]

theorem span {e : H l m n} : head (N:=N) e ≠ idx e 0 :=
  (node_inj (N:=N) e).ne (show (0 : Fin (N+2)) ≠ (0 : Fin (N+1)).succ from (Fin.succ_ne_zero _).symm)

theorem ray_walk (e : H l m n) :
    Walk (pos M (src e)) (M.q (.inl (.inr (edge e)))) (ray M e) := by
  have nt : Function.Injective (idx (N:=N) e) := by
    intro i j h
    exact Fin.succ_injective _ (node_inj (N:=N) e (a₁:=i.succ) (a₂:=j.succ) h)
  have hw := Arc.chain_walk (fun i : Fin (N+1) => M.q (idx e i))
    (fun i => M.hx.ne (nt.ne Fin.castSucc_lt_succ.ne))
  have ends : idx (N:=N) e (Fin.last N) = .inl (.inr (edge e)) := by simp [idx]
  rw [ends] at hw
  exact Walk.cons (endpoints (M.hx.ne span)) hw

theorem whole_walk (e : H l m n) : Walk (pos M (src e)) (pos M (dst e)) (whole M e) := by
  have w := ray_walk M (flip e)
  rw [src_flip,edge_flip] at w
  exact walk_add (ray_walk M e) (walk_rev w)

theorem mem_tail {e : H l m n} {s} (hs : s ∈ tail M e) :
    ∃ i, i ≠ 0 ∧ s = part M.q e i := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
  exact ⟨i.succ, Fin.succ_ne_zero _, hi.symm⟩

theorem mem_ray {e : H l m n} {s} (hs : s ∈ ray M e) :
    ∃ i, s = part M.q e i := by
  rcases List.mem_cons.mp hs with h|h
  · exact ⟨0,h⟩
  · obtain ⟨i,_,hi⟩ := mem_tail M h
    exact ⟨i,hi⟩

theorem mem_whole {e : H l m n} {s} (hs : s ∈ whole M e) :
    ∃ g, edge g = edge e ∧ s ∈ ray M g := by
  rcases List.mem_append.mp hs with h|h
  · exact ⟨_,rfl,h⟩
  · exact ⟨_,edge_flip e,List.mem_reverse.mp h⟩

theorem separate_whole {e d : H l m n} (h : Upper.Separate (edge e) (edge d))
    {s t} (hs : s ∈ whole M e) (ht : t ∈ whole M d) : Segment.Separate s t := by
  obtain ⟨e',he',hs'⟩ := mem_whole M hs
  obtain ⟨d',hd',ht'⟩ := mem_whole M ht
  obtain ⟨i,rfl⟩ := mem_ray M hs'
  obtain ⟨j,rfl⟩ := mem_ray M ht'
  rw [← he',← hd'] at h
  exact sep_free M ⟨fun eq => share eq h,fun eq => h.1 (congrArg (fun x => (Upper.ends x).1) eq)⟩ i j

theorem far_whole {e d : H l m n}
    (h : Disjoint (Set.range (D.arc (edge e))) (Set.range (D.arc (edge d)))) :
    number (whole M e) (whole M d) = 0 := by
  apply Arc.no_hits
  intro s hs t ht
  obtain ⟨e',he',hs'⟩ := mem_whole M hs
  obtain ⟨d',hd',ht'⟩ := mem_whole M ht
  obtain ⟨i,rfl⟩ := mem_ray M hs'
  obtain ⟨j,rfl⟩ := mem_ray M ht'
  rw [← he',← hd'] at h
  have sub (g : H l m n) : Set.range (half D g) ⊆ Set.range (D.arc (edge g)) := by
    rintro z ⟨u,rfl⟩; exact ⟨param g u,rfl⟩
  exact M.far _ _ (h.mono (sub e') (sub d')) i j

#print axioms whole_walk
#print axioms separate_whole
#print axioms far_whole
end
end Harborth.TripArc.Dart
