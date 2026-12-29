import SpokeKeysWeight
import SpokeEvenPairing
import FamilyMoments
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Family Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K]
open Harborth.ParallelSmallOdd Harborth.BasePaper.Pencil Coupled
variable {h : ℕ}
    (G : Grid K 11 8) (A : MatrixU K 5 4 h)
    (D : TripArc.Stars 11 8 (2*h+1))

def table (e b f : ℕ) (y : Cell 5 4) (v : Term 5 4) :=
  (den G.w v)⁻¹ * G.w v ^ e * (den G.s y.1)⁻¹ * (den G.t y.2)⁻¹ *
    G.t y.2 ^ b * G.s y.1 ^ f * highest A 3 (G.w v) (G.t y.2) (G.s y.1)

def flow (R : Pairing K 11 8) (t : Fin 8) :
    (Cell 5 4 → Term 5 4 → K) →ₗ[K] K where
  toFun v := ∑ x : Cell 5 4, ∑ y : Cell 5 4, fill 0 t (v y) x * R x.1 x.2 y.1 y.2
  map_add' := by intros; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_assoc]

lemma flow_pair (R : Pairing K 11 8) (t) (M : Term 5 4 → K) (B : Cell 5 4 → K) :
    flow R t (fun y v => M v * B y) =
      ∑ x : Cell 5 4, ∑ y : Cell 5 4, fill 0 t M x * B y * R x.1 x.2 y.1 y.2 := by
  have e (y) : (fun v => M v * B y) = B y • M := by funext v; simp [mul_comm]
  simp only [flow,LinearMap.coe_mk,AddHom.coe_mk,e,map_smul,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma table_eq (e b f : ℕ) :
    table G A e b f =
      ∑ p, ∑ q, if p.k+3 = h then A p q •
        (fun y v => G.spoke e p.j v * coupled G q b f 3 y.1 y.2) else 0 := by
  funext y v
  simp only [table,highest,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · simp only [Pi.smul_apply,smul_eq_mul,Grid.spoke,coupled,Grid.base,div_eq_mul_inv,
      ← inv_pow]
    ring
  · simp

theorem flow_zero [CharP K 2] (ho : Terminal G D A 3) (t) (e b f : ℕ)
    (he : e ≤ 8) (hb : b ≤ 6) (hf : f ≤ 8) :
    flow (evenData D G.s G.t G.hs G.ht).matrix t (table G A e b f) = 0 := by
  rw [← ho 0 t e b f (by omega) (by omega) (by omega),table_eq G A]
  simp only [map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split
  · rw [map_smul,flow_pair]
    simp only [evenData_matrix,smul_eq_mul]
  · exact map_zero _
#print axioms flow_zero
end
end Harborth.BasePaper.Spoke.Cubic
