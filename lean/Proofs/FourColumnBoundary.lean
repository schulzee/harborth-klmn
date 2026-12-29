import FourColumnBoundaryBottom
import FourColumnInversion

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
variable {h : ℕ} {U : I a h → I a h → K} {G : Grid K (2*a+1) 4} {u : Fin 4 → K}
  {φ : K →+* Fr K} {c : Fr K} {P : Coefs K a} {J : NoPole.Tensor K a 2}
  (A : Reduced U G.s G.t u φ c P J)

open Harborth.EvenStage
def asGrid (T : R4 K n) (y x : Pt n) := T x.1 x.2 y.1 y.2

lemma vertical_table (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2)
    (hs : Function.Injective s) (p q e f : ℕ) (he : e < a) (y : Pt (2*a+1)) (i : Fin 4) :
    takeMarg K _ (asGrid (table s u J p q e f)) y (.inr i) = 0 := by
  change ∑ r, table s u J p q e f r i y.1 y.2 = 0
  rw [Harborth.FourColumn.table_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  rw [← mul_sum,← sum_mul,vertical hs u _ (by omega),zero_mul,mul_zero]

lemma flow_pair_star (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2)
    (hs : Function.Injective s) (R : R4 K (2*a+1)) (i k) (p q e f : ℕ) (he : e < a) :
    flow R i k (takeMarg K _ (asGrid (table s u J p q e f))) =
      L s u R k (contracted s u J p) q e f := by
  rw [flow_col _ _ _ _ (vertical_table s u J hs _ _ _ _ he),← star_contract]
  simp only [takeMarg,LinearMap.coe_mk,AddHom.coe_mk,marg,asGrid,sum_mul,Harborth.FourColumn.pair,Harborth.FourColumn.star]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

lemma reduced_eq (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2) (q e f : ℕ) :
    reducedGrid s u J q e f =
      asGrid (table s u J 2 q e f) + asGrid (table s u J 1 (q+1) e f) := by
  funext y x
  simp only [reducedGrid,asGrid,Pi.add_apply,table,mon,pow_succ]
  ring

lemma contract_eq (s : Fin (2*a+1) → K) (u : Fin 4 → K) (J : NoPole.Tensor K a 2)
    (inj : Function.Injective u) (low : Low J) (R : R4 K (2*a+1)) (k) (q e f : ℕ) :
    L s u R k (contracted s u J 2) q e f =
      L s u R k (midJ s u J) q e f +
        (∑ i, wt u 2 i * u i ^ 2) * L s u R k (fun r _ t => topH s J r t) q e f := by
  simp only [L,contract2 s inj low,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [CharP K 2]
include A

theorem boundary (D : TripArc.Stars (2*a+1) 4 (2*h+1))
    (terms : Coupled.Terminal G D U 1) (grid : Coupled.GridOnly G D U 1)
    (sup : Supported U) (ht : ∀ i, G.t i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (inj : Function.Injective u) (low : Low J) (hs : ∀ r, G.s r ≠ 0) (k : Fin 4) :
    Step2 a G.s u (ribbon D K) k (topH G.s J) (midJ G.s u J) := by
  have top := boundary_top A D terms sup ht hu inj low hs k
  refine ⟨top,?_⟩
  intro q e f hq he hf
  let i : Fin (2*a+1) := ⟨0,by omega⟩
  have h := fill_grid G D U ht sup grid i k e (1-q) f he (by omega) hf
  have z := flow_red D φ (scaleG u c q) i k _ _
    (marg_red _ _ _ _ (grid_limit A hu q e f hq)) h
  have one : contracted G.s u J 1 = fun r _ t => topH G.s J r t :=
    funext fun r => funext fun j => funext fun t => contract_one inj low _ _ _
  rw [reduced_eq,map_add,map_add,flow_pair_star _ _ _ G.hs _ _ _ _ _ _ _ he,
    flow_pair_star _ _ _ G.hs _ _ _ _ _ _ _ he,contract_eq _ _ _ inj low,one,
    top q e f (by omega) he hf,top (q+1) e f (by omega) he hf,mul_zero,add_zero,add_zero] at z
  exact z

#print axioms boundary
end
end Harborth.BasePaper.Spoke.Four
