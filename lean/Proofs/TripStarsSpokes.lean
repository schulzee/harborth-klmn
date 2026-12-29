import TripStarsWalk

namespace Harborth.TripArc.Dart
open Harborth.Ribbon Harborth.Ribbon.Straight
noncomputable section
variable {l m n N : ℕ} {D : Drawing l m n} (M : Mesh D N)
variable {e d : H l m n}

theorem apart_rays (h : src e ≠ src d) (diff : edge e ≠ edge d)
    (incident : ¬ Upper.Separate (edge e) (edge d)) : Apart (ray M e) (ray M d) := by
  intro s hs t ht
  obtain ⟨i,rfl⟩ := mem_ray M hs
  obtain ⟨j,rfl⟩ := mem_ray M ht
  refine Arc.clear (sep_free M ⟨h,diff⟩ i j) (M.far e d ?_ i j)
  apply Set.disjoint_left.mpr
  rintro z ⟨u,rfl⟩ ⟨v,eq⟩
  exact h (contact D diff incident eq.symm).1

theorem apart_rest (h : siblings e d) (k : dst e ≠ dst d) : Apart (rest M e) (whole M d) := by
  have inc := share h.1
  intro s hs t ht
  rcases List.mem_append.mp hs with a|a <;> rcases List.mem_append.mp ht with b|b
  · obtain ⟨i,hi,rfl⟩ := mem_tail M a
    obtain ⟨j,rfl⟩ := mem_ray M b
    exact Arc.clear (sep_sibling M h i j hi) (M.star e d h i j hi)
  · refine apart_rays M (e:=e) (d:=flip d) ?_ (by rw [edge_flip]; exact h.2)
      (by rwa [edge_flip]) _ (List.mem_cons_of_mem _ a) _ (List.mem_reverse.mp b)
    rw [src_flip,h.1]
    exact ne d
  · refine apart_rays M (e:=flip e) (d:=d) ?_ (by rw [edge_flip]; exact h.2)
      (by rwa [edge_flip]) _ (List.mem_reverse.mp a) _ b
    rw [src_flip,← h.1]
    exact (ne e).symm
  · exact apart_rays M (e:=flip e) (d:=flip d) k (by rw [edge_flip,edge_flip]; exact h.2)
      (by rwa [edge_flip,edge_flip]) _ (List.mem_reverse.mp a) _ (List.mem_reverse.mp b)

def order (e : H l m n) := key (pos M (src e)) (bend M e)

theorem initial (h : siblings e d) : order M e ≠ order M d ∧
    Segment.Joint (front M e) (front M d) (decide (order M e < order M d)) := by
  have headEq : head (N:=N) d = head e := by simp [head,h.1]
  have ed : idx (N:=N) e 0 ≠ idx d 0 :=
    sibling_ne h (0:Fin (N+1)).succ (0:Fin (N+1)).succ (Fin.succ_ne_zero _)
  have u := span (N:=N) (e:=e)
  have v : head (N:=N) e ≠ idx d 0 := by rw [← headEq]; exact span
  unfold order front
  rw [← h.1]
  exact ⟨key_ne (M.hx.ne u) (M.hx.ne v) (M.hx.ne ed) (M.det _ _ _ u v ed),
    joint (M.hx.ne u) (M.hx.ne v) (M.hx.ne ed) (M.det _ _ _ u v ed)⟩

theorem spokes (h : siblings e d) (k : dst e ≠ dst d) :
    Pair (whole M e) (whole M d) (decide (order M e < order M d)) := by
  refine Pair.meet (as:=[]) (cs:=[]) (s:=front M e) (t:=front M d)
    (bs:=rest M e) (ds:=rest M d) (.inl (initial M h).2) (apart_rest M h k) ?_
  intro s hs t ht
  obtain rfl := List.mem_singleton.mp hs
  exact (apart_rest M ⟨h.1.symm,h.2.symm⟩ k.symm t ht _ (List.mem_cons_self ..)).symm

theorem clean (h : siblings e d) (k : dst e ≠ dst d) :
    number (whole M e) (whole M d) = 0 := by
  have no (s) (a : s ∈ whole M e) (t) (b : t ∈ whole M d) : ¬ Segment.Proper s t := by
    change s ∈ front M e :: rest M e at a
    change t ∈ front M d :: rest M d at b
    rcases List.mem_cons.mp a with rfl|a'
    · rcases List.mem_cons.mp b with rfl|b'
      · unfold front
        rw [← h.1]
        have ha := endpoints (M.hx.ne (span (N:=N) (e:=e)))
        have hb := endpoints (M.hx.ne (span (N:=N) (e:=d)))
        rw [show head (N:=N) d = head e by simp [head,h.1]] at hb
        apply Two.GridModel.Polygonal.no_common (p:=M.q (head e))
        · exact ha.elim (fun z => .inl z.1) (fun z => .inr z.1)
        · exact hb.elim (fun z => .inl z.1) (fun z => .inr z.1)
      · exact fun x => (apart_rest M ⟨h.1.symm,h.2.symm⟩ k.symm t b' _ a).symm.2
          ((Segment.cross_iff_proper _ _).mpr x)
    · exact fun x => (apart_rest M h k s a' t b).2 ((Segment.cross_iff_proper _ _).mpr x)
  unfold number
  apply List.sum_eq_zero
  intro k hk
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hk
  apply List.sum_eq_zero
  intro j hj
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
  exact if_neg (no s hs t ht)

#print axioms spokes
#print axioms clean
end
end Harborth.TripArc.Dart
