import TwoEven47GridBHigh
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap
set_option maxHeartbeats 500000
def dualTest (D : B1 a d) : BSpace a d →ₗ[K a d] Dual (K a d) (GSpace a d) :=
  LinearMap.mk₂ _ (fun l x => form D x.val l.val)
    (by intros; rw [Submodule.coe_add,map_add])
    (by intros; rw [Submodule.coe_smul_of_tower,map_smul])
    (by intros; rw [Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intros; rw [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply])

theorem b_bound (D : B1 a d) :
    finrank (K a d) (range (dualTest D)).dualCoannihilator ≤
      finrank (K a d) (middleB D) := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (dualTest D))
  have g := (dualTest D).finrank_range_add_finrank_ker
  rw [gdim] at h
  have e := Nat.add_left_cancel (h.trans g.symm)
  rw [e]
  let f := (BSpace a d).subtype.domRestrict (ker (dualTest D))
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← finrank_range_of_inj inj]
  apply Submodule.finrank_mono
  rintro _ ⟨l,rfl⟩
  apply B_high D l.val.property
  intro G hG
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp l.property) ⟨G,hG⟩

#print axioms b_bound
end
end Harborth.TwoEven47.Grid
