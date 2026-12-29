import ThreeOdd47Back
import ThreeOdd47Quotient
open Harborth.TwoEven47 (atNodes)
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (w : Fin n → K a d)
def read (j : ℕ) : Vec (a+d+1) n t (K a d) →ₗ[K a d] (Fin n → Trace (a+d+1) j → K a d) where
  toFun v c z := ∑ m : Fin t, (v (.inl (z.2,m))).coeff z.1.val * w c ^ m.val
  map_add' := by intros; funext c z; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext c z; simp [mul_sum,mul_assoc]

variable (hs : l+m = a+d+1)
theorem coeff_front (f : Block l m (a+d+1) j → (K a d)[X]) (h : Fin (a+d+1)) (m : Fin t) (z : Fin (a+d+1-1-2*j)) :
    (front t f (h,m)).coeff z.val =
    ∑ i, if collapse (j:=j) hs i = (z,h) then (f i).coeff m.val else 0 := by
  simp only [front,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  by_cases g : i.2.2 = h
  · simp only [g,if_true,coeff_C_mul,coeff_X_pow,Prod.ext_iff,collapse]
    simp [← Fin.val_inj,eq_comm]
  simp [g,collapse]

theorem read_lift (o : Bool) {f : Block l m (a+d+1) j → (K a d)[X]} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d+1) n t → O a → O d → K a d) :
    read w j (lift o t f aux) = atNodes w (traceMap (K a d) j hs) f := by
  funext c z
  have e (i : Block l m (a+d+1) j) : (f i).eval (w c) = ∑ m : Fin t, (f i).coeff m.val * w c ^ m.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp hf i)) (w c)
  change ∑ m : Fin t, (front t f (z.2,m)).coeff z.1.val * w c ^ m.val =
    traceMap (K a d) j hs (ev (w c) f) z
  simp only [coeff_front (j:=j) hs,traceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,ev_apply,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases g : collapse (j:=j) hs i = z
  · simp [g]
  simp [g,Ne.symm g,Pi.single_apply]

#print axioms read_lift
end
end Harborth.ThreeOdd47.Mixed

