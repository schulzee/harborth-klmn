import TwoEven47ProductFree
import TwoEven47Mix
namespace Harborth.TwoEven47.Positive
open Even47 Even47.Ordered Even47.Path Finset Special
noncomputable section
variable {a d j k i : ℕ} {D : B1 a d} {z w : ℕ → Slot a d}
set_option maxHeartbeats 1200000

open Grid
variable (F : Full D) (ha : 2 ≤ a) (hd : 2 ≤ d)

theorem trimA (j : Level a d) (x : ↥(limA D j.val)) :
    rev (tail j.val 0 (fun i => F.eA j i x)) ∈ spanOf (trimmed a d) := by
  have h := (mem_Icc.mp j.property).1
  refine rev_trim (fun i hi => F.shapeA j i hi x) ?_
  unfold ShapeA; intros; omega

theorem trimB (j : Level a d) (x : ↥(limB D j.val)) :
    rev (tail j.val 0 (fun i => F.eB j i x)) ∈ spanOf (trimmed a d) := by
  have h := (mem_Icc.mp j.property).1
  refine rev_trim (fun i hi => F.shapeB j i hi x) ?_
  unfold ShapeB; intros; omega

private theorem zero_pair {u v : K a d} (hu : u = 0) (hv : v = 0) : u+v = 0 := by rw [hu,hv,zero_add]
include ha hd in
theorem tests (extA : ∀ j x, extendA (F.readyA j x)) :
    ∀ J ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift,
    ∀ L ∈ center D ⊔ LinearMap.range F.toLiftFamily.lift, form D J L = 0 := by
  intro J hJ L hL
  obtain ⟨p,hp,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hJ
  obtain ⟨q,hq,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hL
  rw [map_add (form D),LinearMap.add_apply,map_add,map_add,center_tests hp hq,zero_add]
  rw [lift_sum F x,lift_sum F y]
  refine zero_pair ?_ (zero_pair ?_ ?_)
  · rw [map_sum];apply sum_eq_zero;intro k _
    rw [map_add,← via,← via]
    refine zero_pair ?_ (centralB (F.readyB k _) (mem_Icc.mp k.property).1 ha hd hp)
    refine short_product (center_trim hp).1 (trimA F k _) ?_
    unfold trimmed; intros; omega
  · rw [map_sum,LinearMap.sum_apply];apply sum_eq_zero;intro j _
    rw [map_add (form D),LinearMap.add_apply,← via,← via]
    refine zero_pair (centralA (F.readyA j _) (mem_Icc.mp j.property).1 ha hd hq) ?_
    refine short_product (trimB F j _) (center_trim hq).2 ?_
    unfold trimmed; intros; omega
  · rw [map_sum (form D),LinearMap.sum_apply];apply sum_eq_zero;intro j _
    rw [map_sum];apply sum_eq_zero;intro k _
    have hj := (mem_Icc.mp j.property).1
    have hk := (mem_Icc.mp k.property).1
    rw [map_add (form D),LinearMap.add_apply,map_add,map_add,← via,← via,← via,← via]
    simp only [show ∀ L : Slot a d, rev (rev L) = L from fun _ => rfl]
    refine zero_pair (zero_pair ?_ ?_) (zero_pair ?_ ?_)
    · exact selfA (F.readyA j (x j).1) (fun i h => F.shapeA j i h (x j).1) hk (fun i h => F.shapeA k i h (y k).1)
    · exact mixed_zero (F.readyA j (x j).1) (F.readyB k (y k).2) hj hk ha hd
        (fun i h => F.shapeA j i h (x j).1) (fun i h => F.shapeB k i h (y k).2) (extA j (x j).1)
    · refine short_product (trimB F j _) (trimA F k _) ?_
      unfold trimmed; intros; omega
    · rw [mul_right_comm]
      exact selfB (F.readyB k (y k).2) (fun i h => F.shapeB k i h (y k).2) hj (fun i h => F.shapeB j i h (x j).2)

#print axioms tests
end
end Harborth.TwoEven47.Positive
