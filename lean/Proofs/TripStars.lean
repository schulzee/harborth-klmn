import TripStarsSpokes

/-! Polygonal approximation with a consistent order of the spokes at every
vertex. Counting only odd independent pairs allows repeated crossings. -/
namespace Harborth.TripArc
open Harborth.Upper
open scoped Classical
noncomputable section
variable {l m n N : ℕ} {D : Drawing l m n}

namespace Dart
variable (M : Mesh D N)

def pieces (a b : V l m n) :=
  if h : color a ≠ color b then whole M ⟨(a,b),h⟩ else []

def ord (a b : V l m n) :=
  if h : color a ≠ color b then order M ⟨(a,b),h⟩ else toLex (0,0)

lemma same_source {a b c : V l m n} (x : color a ≠ color b) (y : color a ≠ color c)
    (z : b ≠ c) : siblings (⟨(a,b),x⟩ : H l m n) ⟨(a,c),y⟩ :=
  ⟨rfl,edge_ne rfl z⟩

def make : Stars l m n where
  pos := pos M
  inj := fun _ _ h => Sum.inl.inj (Sum.inl.inj (M.hx (congrArg Prod.fst h)))
  pieces := pieces M
  rev := by
    intro a b h
    rw [pieces,dif_pos h.symm,pieces,dif_pos h]
    exact rev M ⟨(a,b),h⟩
  path := by
    intro a b h
    rw [pieces,dif_pos h]
    exact whole_walk M ⟨(a,b),h⟩
  regular := by
    intro a b c d x y i j k r
    rw [pieces,dif_pos x,pieces,dif_pos y]
    intro s hs t ht
    exact separate_whole M (e:=⟨(a,b),x⟩) (d:=⟨(c,d),y⟩) (separate i j k r) hs ht
  clean := by
    intro a b c x y z
    rw [pieces,dif_pos x,pieces,dif_pos y]
    exact clean M (same_source x y z) z
  order := ord M
  distinct := by
    intro a b c x y z
    rw [ord,dif_pos x,ord,dif_pos y]
    exact (initial M (same_source x y z)).1
  spokes := by
    intro a b c x y z
    rw [pieces,dif_pos x,pieces,dif_pos y,ord,dif_pos x,ord,dif_pos y]
    exact spokes M (same_source x y z) z

theorem make_le : (make M).cr ≤ count D := by
  have path (e : Edge l m n) : (make M).pathOf e = whole M (forward e) := by
    change pieces M (ends e).1 (ends e).2 = _
    rw [pieces,dif_pos (edge_color e)]
    rfl
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  by_cases s : Separate e d
  · by_cases hit : hits D e d
    · rw [Stars.wt,if_pos s,if_pos hit]
      omega
    · have dis : Disjoint (Set.range (D.arc (edge (forward e))))
          (Set.range (D.arc (edge (forward d)))) := by
        rw [edge_forward,edge_forward]
        by_contra bad
        exact hit ⟨s,bad⟩
      rw [Stars.wt,if_pos s,path,path,far_whole M dis]
      simp
  · rw [Stars.wt,if_neg s]
    exact Nat.zero_le _

end Dart

theorem stars (D : Drawing l m n) : ∃ P : Stars l m n, P.cr ≤ count D := by
  obtain ⟨N,⟨M⟩⟩ := Dart.build D
  exact ⟨_,Dart.make_le M⟩

#print axioms stars
end
end Harborth.TripArc
