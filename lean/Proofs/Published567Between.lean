import Published567DoubleDefs

/-! Cut the arc at a point strictly between the two prescribed interior
points. Reverse the traversal if necessary. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y c d : Point} {S A B : Set Point}

structure Between (x y c d : Point) (S : Set Point) where
  m : Point
  A : Set Point
  B : Set Point
  left : Polygon x m A
  right : Polygon m y B
  cover : S = A ∪ B
  only : ∀ z ∈ A, z ∈ B → z = m
  first : c ∈ A
  last : d ∈ B
  cm : c ≠ m
  md : m ≠ d

private theorem ordered_cut (a : Polygon x c A) (b : Polygon c y B)
    (only : ∀ z ∈ A, z ∈ B → z = c) (hd : d ∈ B) (cd : c ≠ d) (dy : d ≠ y) :
    Nonempty (Between x y c d (A ∪ B)) := by
  obtain ⟨T,R,t,r,rfl,tr⟩ := b.split_at hd cd dy
  obtain ⟨γ,inj,im⟩ := t.path
  obtain ⟨s,lo,hi⟩ := exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  have cm : c ≠ γ s := fun e => lo.ne (inj (γ.source.trans e))
  have md : γ s ≠ d := fun e => hi.ne (inj (e.trans γ.target.symm))
  obtain ⟨F,G,f,g,rfl,fg⟩ := t.split_at (show γ s ∈ T by rw [← im];exact ⟨s,rfl⟩) cm md
  have af (z) (hz : z ∈ A) (hf : z ∈ F) := only z hz (.inl (.inl hf))
  have gr (z) (hz : z ∈ G) (hr : z ∈ R) := tr z (.inr hz) hr
  refine ⟨⟨γ s,A ∪ F,G ∪ R,a.join f af,g.join r gr,by rw [Set.union_assoc F,Set.union_assoc A],
    ?_,.inl a.ends.2,.inr r.ends.1,cm,md⟩⟩
  rintro z (ha|hf) (hg|hr)
  · have eq := only z ha (.inl (.inr hg))
    exact fg z (eq.symm ▸ f.ends.1) hg
  · have eq := only z ha (.inr hr)
    exact (cd (eq.symm.trans (tr z (.inl (eq.symm ▸ f.ends.1)) hr))).elim
  · exact fg z hf hg
  · have eq := tr z (.inl hf) hr
    exact fg z hf (eq.symm ▸ g.ends.2)

theorem Polygon.between (P : Polygon x y S) (hc : c ∈ S) (hd : d ∈ S)
    (xc : x ≠ c) (cy : c ≠ y) (xd : x ≠ d) (dy : d ≠ y) (cd : c ≠ d) :
    Nonempty (Between x y c d S) ∨ Nonempty (Between y x c d S) := by
  obtain ⟨L,R,l,r,rfl,only⟩ := P.split_at hc xc cy
  rcases hd with a|b
  · right
    rw [Set.union_comm]
    exact ordered_cut r.reverse l.reverse (fun z v h => only z h v) a cd xd.symm
  exact .inl (ordered_cut l r only b cd dy)

#print axioms Polygon.between
end
end Harborth.Arc.Disks
