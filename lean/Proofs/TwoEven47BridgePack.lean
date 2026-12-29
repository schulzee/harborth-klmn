import TwoEven47BridgeBoth
import TwoEven47SingleRow
import TwoEven47RowSum
import TwoEven47GridFinal
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

open Grid Special Even47.Ordered Even47.Path
theorem as_polynomial (F : Positive.Full G) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (tests : ∀ J ∈ Grid.center G ⊔ LinearMap.range F.toLiftFamily.lift,
      ∀ L ∈ Grid.center G ⊔ LinearMap.range F.toLiftFamily.lift, form G J L = 0)
    {J : Ordered.Slot a b} (hj : J ∈ Grid.center G ⊔ LinearMap.range F.toLiftFamily.lift)
    (gone : Ordered.Vanish G J) (di : ∀ i p, J i p i p = 0) :
    ∃ D U V X Y, Both G D U V X Y ∧ tab D = J := by
  obtain ⟨L,hL,_,⟨x,rfl⟩,eq⟩ := Submodule.mem_sup.mp hj
  obtain ⟨C,ec,mid,mid'⟩ := central_table hL
  let left (j : Level a b) := Positive.tail j.val 0 (fun i => F.eA j i (x j).1)
  let right (j : Level a b) := Positive.tail j.val 0 (fun i => F.eB j i (x j).2)
  obtain ⟨U,X,A,ex⟩ := row_sum left (fun j => rowA (mem_Icc.mp j.property).1
    (F.readyA j (x j).1) (fun i h => F.shapeA j i h _))
  obtain ⟨V,Y,B,ey⟩ := row_sum right (fun j => rowB (mem_Icc.mp j.property).1
    (F.readyB j (x j).2) (fun i h => F.shapeB j i h _))
  have ea : tab X ∈ LinearMap.range F.toLiftFamily.lift := by
    refine ⟨fun j => ((x j).1,0),?_⟩
    rw [Positive.lift_sum,ex]
    apply sum_congr rfl
    intro j _
    change left j + Ordered.flipMap a b (Positive.tail j.val 0 (fun i => F.eB j i 0)) = left j
    simp [Positive.tail]
  have eb : Ordered.rev (tab Y) ∈ LinearMap.range F.toLiftFamily.lift := by
    refine ⟨fun j => (0,(x j).2),?_⟩
    rw [Positive.lift_sum,ey]
    change _ = Ordered.flipMap a b (∑ j, right j)
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    change Positive.tail j.val 0 (fun i => F.eA j i 0) + Ordered.rev (right j) = Ordered.rev (right j)
    simp [Positive.tail]
  let D := C + (X + rev Y)
  have ed : tab D = J := by
    unfold D
    rw [map_add,map_add,ec,tab_rev,ex,ey]
    rw [← eq,Positive.lift_sum,sum_add_distrib]
    exact congrArg (fun z => L + ((∑ j, left j) + z)) (map_sum (Ordered.flipMap a b) right univ)
  refine ⟨D,U,V,X,Y,build_both ha hb A B mid mid' rfl ?_ ?_ ?_ ?_,ed⟩
  · unfold Vanish; rwa [ed]
  · rwa [ed]
  · rw [ed];exact tests _ hj _ (Submodule.mem_sup_right eb)
  · rw [ed];exact tests _ (Submodule.mem_sup_right ea) _ hj
#print axioms as_polynomial

end
end Harborth.TwoEven47.Inject
