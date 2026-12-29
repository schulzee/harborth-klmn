import SplitAllJet
import SpokeExtractSlice
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix Finset
open Harborth.BasePaper.Spoke.Extract (univPoly at_coeff)
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] {D : ℕ}
set_option maxHeartbeats 1800000

def finiteTest (A : Matrix J I K[X]) (D : ℕ) (x : I → K) :=
  ∃ Z : Fin (D+1) → I → K, Z 0 = x ∧
    ∀ j, ∀ l : Fin (D+1),
      ∑ i, ∑ b : Fin (l.val+1), (A j i).coeff (l.val-b.val) * Z ⟨b.val,by omega⟩ i = 0

lemma convolution (A : Matrix J I K[X]) (f : I → K[X]) (l : ℕ) (j : J) :
    ((A *ᵥ f) j).coeff l =
    ∑ i, ∑ b : Fin (l+1), (A j i).coeff (l-b.val) * (f i).coeff b.val := by
  simp only [mulVec,dotProduct,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun b => (A j i).coeff (l-b) * (f i).coeff b)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem finite_iff (A : Matrix J I K[X]) (x : I → K) : finiteTest A D x ↔ jets A D x := by
  constructor
  · rintro ⟨Z,zero,h⟩
    let f := fun i => univPoly (fun j => Z j i)
    refine ⟨f,fun i => (at_coeff (fun j => Z j i) 0).trans (congrFun zero i),?_⟩
    intro j l le
    rw [convolution,← h j ⟨l,by omega⟩]
    refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
    exact congrArg (_ * ·) (at_coeff (fun j => Z j i) ⟨b.val,by omega⟩)
  rintro ⟨f,zero,h⟩
  refine ⟨fun l i => (f i).coeff l.val,funext zero,?_⟩
  intro j l
  exact (convolution A f l.val j).symm.trans (h j _ (by omega))

#print axioms finite_iff
end
end Harborth.SplitAll.Trace
