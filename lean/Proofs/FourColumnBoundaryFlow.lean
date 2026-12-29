import FourColumnBoundaryRed
import FourColumnInversionAPI
import SpokeCoupledTarget
import SpokeBalanceTree
import SpokeBalance

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

abbrev Pt (n : ℕ) := Fin n × Fin 4
abbrev Port4 (n : ℕ) := Fin n ⊕ Fin 4
abbrev R4 (K : Type) (n : ℕ) := Harborth.EvenStage.Pairing K n 4

def flow (R : R4 K n) (i : Fin n) (k : Fin 4) :
    (Pt n → Port4 n → K) →ₗ[K] K where
  toFun v := ∑ x : Pt n, ∑ y : Pt n, fill i k (v y) x * R x.1 x.2 y.1 y.2
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_assoc]

def takeMarg (K : Type) [Field K] (n : ℕ) :
    (Pt n → Pt n → K) →ₗ[K] (Pt n → Port4 n → K) where
  toFun f y := marg (f y)
  map_add' := by intro f g; funext y; exact marg_add _ _
  map_smul' := by
    intro t f; funext y v; cases v <;> simp [marg,mul_sum]

lemma flow_pair (R : R4 K n) (i k) (A : Port4 n → K) (B : Pt n → K) :
    flow R i k (fun y v => A v * B y) =
      ∑ x : Pt n, ∑ y : Pt n, fill i k A x * B y * R x.1 x.2 y.1 y.2 := by
  have e (y) : (fun v => A v * B y) = B y • A := by funext v; simp [mul_comm]
  simp only [flow,LinearMap.coe_mk,AddHom.coe_mk,e,map_smul,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma take_pair (A B : Pt n → K) :
    takeMarg K n (fun y x => A x * B y) = fun y v => marg A v * B y := by
  funext y v; cases v <;> simp [takeMarg,marg,sum_mul]

lemma flow_col (R : R4 K n) (i k) (v : Pt n → Port4 n → K)
    (z : ∀ y j, v y (.inr j) = 0) :
    flow R i k v = ∑ j, ∑ r, ∑ t, v (t,j) (.inl r) * R r k t j := by
  have eq (r) : (∑ b, ∑ y : Pt n, fill i k (v y) (r,b) * R r b y.1 y.2) =
      ∑ y : Pt n, v y (.inl r) * R r k y.1 y.2 := by
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [fill,z]
    intro b _ hb
    simp [fill,hb,z]
  change (∑ x : Pt n, ∑ y : Pt n, fill i k (v y) x * R x.1 x.2 y.1 y.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [eq]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm,Fintype.sum_prod_type]

#print axioms flow_col
end
end Harborth.BasePaper.Spoke.Four
