import Even47BandJoin
import Even47BandCross

/-! Parallel strands along an arbitrary simple polygon. A separating
linear functional supplies a common transverse direction at every bend. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.Arc.Disks Filter Topology
noncomputable section
variable {x y z : Point} {S T : Set Point}

theorem oriented {U : Set Point} (c : Convex ℝ U) (cl : IsClosed U) (h : (0:Point) ∉ U) :
    ∃ u : Point, ∀ p q : Point, q-p ∈ U → left p q u := by
  obtain ⟨f,b,hb,sep⟩ := geometric_hahn_banach_point_closed c cl h
  rw [map_zero] at hb
  let u : Point := (-f (0,1), f (1,0))
  have coord (p : Point) : f p = p.1*f (1,0) + p.2*f (0,1) := by
    calc
      _ = f (p.1 • ((1,0):Point) + p.2 • ((0,1):Point)) := by simp
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  refine ⟨u,fun p q pq => ?_⟩
  have v := hb.trans (sep _ pq)
  rw [coord] at v
  simp [left,side,det,u] at v ⊢
  linarith

lemma direction (ne : x ≠ y) : ∃ u, left x y u := by
  obtain ⟨u,h⟩ := oriented (convex_singleton (y-x)) isClosed_singleton
    (by simpa [eq_comm,sub_eq_zero] using ne)
  exact ⟨u,h x y rfl⟩

theorem bend (a : x ≠ y) (b : y ≠ z)
    (only : ∀ p ∈ Seg x y, p ∈ Seg y z → p = y) :
    ∃ v, left x y v ∧ left y z v := by
  have off : (0:Point) ∉ Seg (y-x) (z-y) := by
    rintro ⟨s,t,hs,ht,add,eq⟩
    have common : s • x + t • y = s • y + t • z := by
      rw [smul_sub,smul_sub] at eq
      exact by linear_combination (norm := module) -eq
    have p := only _ ⟨s,t,hs,ht,add,rfl⟩ ⟨s,t,hs,ht,add,common.symm⟩
    have e : s • (x-y) = 0 := by
      rw [smul_sub,sub_eq_zero]
      calc
        _ = s • x + t • y - t • y := by abel
        _ = y - t • y := by rw [p]
        _ = _ := by rw [show s = 1-t by linarith, sub_smul, one_smul]
    have sz := (smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr a)
    subst s
    simp at add
    subst t
    simp [sub_ne_zero.mpr b.symm] at eq
  have closed : IsClosed (Seg (y-x) (z-y)) := by
    unfold Seg
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨v,h⟩ := oriented (convex_segment _ _) closed off
  exact ⟨v,h x y (left_mem_segment ..),h y z (right_mem_segment ..)⟩


theorem polygon_bundle (p : Polygon x y S) :
    ∃ a b : Point, x ≠ a ∧ b ≠ y ∧ Seg x a ⊆ S ∧ Seg b y ⊆ S ∧
      ∀ u v, left x a u → left b y v → ∃ F, Bundle x y S u v F := by
  induction p with
  | @straight x y ne =>
    exact ⟨y,x,ne,ne,Set.Subset.rfl,Set.Subset.rfl,fun _ _ h k => ⟨_,segment_bundle h k⟩⟩
  | @join x y z S T p q only ih jh =>
    obtain ⟨a,b,xa,by',A,B,h⟩ := ih
    obtain ⟨c,d,yc,dz,C,D,k⟩ := jh
    obtain ⟨v,l,r⟩ := bend by' yc (fun i m n => only i (B m) (C n))
    refine ⟨a,d,xa,dz,A.trans Set.subset_union_left,D.trans Set.subset_union_right,?_⟩
    intro u w f g
    obtain ⟨F,hF⟩ := h u v f l
    obtain ⟨G,hG⟩ := k v w r g
    exact ⟨_,hF.join hG (left_ne l) only⟩

theorem exists_bundle (p : Polygon x y S) :
    ∃ u v F, Bundle x y S u v F := by
  obtain ⟨a,b,ha,hb,_,_,f⟩ := polygon_bundle p
  obtain ⟨u,h⟩ := direction ha
  obtain ⟨v,k⟩ := direction hb
  exact ⟨u,v,f u v h k⟩

#print axioms bend
#print axioms polygon_bundle
#print axioms exists_bundle
end
end Harborth.Even47.Band
