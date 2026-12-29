import TwoEven47Back
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (y : Fin n → K a d)
def read (j : ℕ) : Vec (a+d) n t (K a d) →ₗ[K a d] (Fin n → Trace a d j → K a d) where
  toFun v c z := ∑ m : Fin t, (v (.inl (z.2,m))).coeff z.1.val * y c ^ m.val
  map_add' := by intros; funext c z; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext c z; simp [mul_sum,mul_assoc]

theorem coeff_front (f : PolyBox a d j) (h : Fin (a+d)) (m : Fin t) (z : Fin ((a-j)+(d-j)-1)) :
    (front t f (h,m)).coeff z.val =
    ∑ i, if collapse i = (z,h) then (f i).coeff m.val else 0 := by
  simp only [front,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  by_cases g : i.2.2 = h
  · simp only [g,if_true,coeff_C_mul,coeff_X_pow,Prod.ext_iff,collapse]
    simp [← Fin.val_inj,eq_comm]
  simp [g,collapse]

theorem read_lift {f : PolyBox a d j} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d) n t → A a → A d → K a d) :
    read y j (lift t f aux) = atNodes y (traceMap a d j) f := by
  funext c z
  have e (i : Box a d j) : (f i).eval (y c) = ∑ m : Fin t, (f i).coeff m.val * y c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (y c)
  change ∑ m : Fin t, (front t f (z.2,m)).coeff z.1.val * y c ^ m.val =
    traceMap a d j (ev (y c) f) z
  simp only [coeff_front,traceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,ev_apply,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : collapse i = z
  · simp [g]
  simp [g,Ne.symm g,Pi.single_apply]

#print axioms read_lift
end
end Harborth.TwoEven47
