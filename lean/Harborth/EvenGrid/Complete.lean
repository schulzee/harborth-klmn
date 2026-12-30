import Harborth.EvenGrid.Exchange
import Harborth.EvenGrid.Descent
import Harborth.OneGrid.EvenSpace.Trim

/-!
# Injectivity for an even grid: Complete
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: BridgePack, Complete. Main result: `exact_grid`, the first inequality on one even grid
(Theorem `thm:first`).
-/

/-! ### BridgePack -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

open Grid Special Common.Ordered Common.Path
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

end
end Harborth.EvenGrid.Inject
end

/-! ### Complete -/
section
namespace Harborth.EvenGrid
open Common Inject

theorem unique_grid : Positive.Uniqueness := by
  intro a b G F ha hb tests J hj hv di
  obtain ⟨D,U,V,X,Y,h,e⟩ := as_polynomial F ha hb tests hj hv di
  have eq := prepared_zero ha hb (sum_prepared ha hb h)
  have sym : rev D = D := by
    have hh := congrArg (D + ·) eq
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] at hh
    exact hh
  have z := prepared_zero ha hb (symmetric_prepared ha hb h sym)
  rw [← e,z,map_zero]

theorem exact_grid : ExactGrid := Positive.exact_of_unique unique_grid

end Harborth.EvenGrid
end
