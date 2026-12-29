import SpokeKeysCycles
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

variable [CharP K 2] {G : Grid K (2*a+1) (2*d)}
    {F : PolyMat K a d h} (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))

/-- Restore all omitted terms after lifting the first boundary. -/
theorem raw_zero (data : Spoke.Data G D F m n L)
    (ht : ∀ j, G.t j ≠ 0) {P : Pairing K (2*a+1) (2*d)} (hp : Path P)
    {b r t k l : ℕ} (hb : b ≤ L)
    (hr : r+b < d) (ht' : t < d+b) (hk : k+b ≤ a) (hl : l ≤ a+b) :
    contract ((evenData D G.s G.t G.hs G.ht).along P).lift
      (raw G (U F n) b r t k l) = 0 := by
  rw [← data.grid b (r+b) k t l hb hr (by omega) ht' hl,raw_eq]
  simp only [map_sum,map_smul,smul_eq_mul,contract_bil]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases nz : U F n p q = 0
  · simp [nz]
  have hi := data.ord.support data.strict nz
  let E := evenData D G.s G.t G.hs G.ht
  by_cases cut : p.k+b ≤ h
  · have cyc := second_cycle G ht q (by have := data.strict; omega) ht' hl
    rw [if_pos cut]
    change U F n p q * bil (EvenStage.lift E.matrix P) _ _ = _
    rw [lift_right (evenData_orthogonal D _ _ G.hs G.ht) hp _ _ cyc]
    simp only [bil,mul_sum,Fintype.sum_prod_type,evenData_matrix,retained G ht p cut]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    unfold second; ring
  · rw [if_neg cut]
    change U F n p q * bil (EvenStage.lift E.matrix P) _ _ = _
    rw [lift_left hp _ _ (omitted_cycle G ht p (by omega) hr hk),mul_zero]

#print axioms raw_zero
end
end Harborth.BasePaper.Spoke.Keys
