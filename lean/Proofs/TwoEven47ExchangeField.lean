import TwoEven47ExchangeSlot
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset Harborth.TwoEven47.Positive Special
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 1200000
open Even47.Limits Harborth.EvenStage.OrderOne.Shift

def extK : Ext a d ≃+* Ext d a :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (scalar : K a d ≃+* K d a))

theorem ext_inc (p : Polynomial (K a d)) :
    extK (inc p) = inc (p.map scalar.toRingHom) := by
  rw [extK,inc,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem ext_emb (r : K a d) : extK (emb a d r) = emb d a (scalar r) := by
  change extK (inc (Polynomial.C r)) = _
  rw [ext_inc,Polynomial.map_C]
  rfl

theorem ext_eps : extK (eps (K a d)) = eps (K d a) := by
  rw [eps,ext_inc,Polynomial.map_X]
  rfl

theorem label (t : T a d) : extK (labB t) = labA (side t) := by
  cases t <;> simp [labA,labB,side,ext_eps,ext_emb,sx,uy]

theorem ext_weight (t : T a d) : extK (weight labB t) = weight labA (side t) := by
  unfold weight
  rw [map_prod]
  refine prod_bij' (fun i _ => side i) (fun i _ => side.symm i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp_all
  · intro i hi
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (side.symm_apply_eq.mp h),mem_univ _⟩
  · intros; exact side.symm_apply_apply _
  · intros; exact side.apply_symm_apply _
  · intros; rw [map_inv₀,map_add,label,label]

theorem ext_wp (p : A a) :
    extK (weight (emb a d ∘ s) p) = weight (emb d a ∘ u) p := by
  simp only [weight,Function.comp_apply,map_prod,map_inv₀,map_add,ext_emb,sx]

theorem ext_wq (q : A d) :
    extK (weight (emb a d ∘ u) q) = weight (emb d a ∘ s) q := by
  simp only [weight,Function.comp_apply,map_prod,map_inv₀,map_add,ext_emb,uy]

def bx : Box a d j ≃ Box d a j where
  toFun i := (i.2.1,i.1,finCongr (Nat.add_comm a d) i.2.2)
  invFun i := (i.2.1,i.1,finCongr (Nat.add_comm d a) i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def tx : Tests a d j ≃ Tests d a j where
  toFun i := (i.2.1,i.1,finCongr (Nat.add_comm a d) i.2.2)
  invFun i := (i.2.1,i.1,finCongr (Nat.add_comm d a) i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms ext_weight
end
end Harborth.TwoEven47.Exchange
