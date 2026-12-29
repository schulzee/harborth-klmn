import SpokeKeysLimit
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}


lemma lift_fixed (E : EvenStage.Data K m n) (φ : K →+* Fr K) (i₀ j₀ p i q j) :
    φ ((E.along (root i₀ j₀)).lift p i q j) =
      cst K ((E.along (root i₀ j₀)).lift p i q j) := by
  simp only [EvenStage.Data.along,EvenStage.Data.replaceLift,lift_root,EvenStage.Data.matrix,
    map_add,map_sub,apply_ite φ,apply_ite (cst K),map_zero,map_one]

variable [CharP K 2]

theorem tests {G : Grid K (2*a+1) (2*d)} {F : PolyMat K a d h}
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1)) (data : Spoke.Data G D F m n L)
    (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0) (φ : K →+* Fr K)
    (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹) (ft : ∀ j, φ (G.t j) = cst K (G.t j))
    (c : Fr K) (V : K → K → K → K → K)
    (red : ∀ r i t j, Red (c * φ (gridVal (U F n) (G.t i) (G.s r) (G.t j) (G.s t)))
      (((G.s r)^a)⁻¹ * ((G.s t)^a)⁻¹ * V (G.t i) (G.s r) (G.t j) (G.s t)))
    (i₀ j₀) : Tests ((evenData D G.s G.t G.hs G.ht).along (root i₀ j₀)) L V := by
  intro b hb r t k l hr ht' hk hl
  have z := raw_zero D data ht (path_root i₀ j₀) (k:=a-k-b) (l:=a+b-l)
    hb hr ht' (by omega) (by omega)
  let E := (evenData D G.s G.t G.hs G.ht).along (root i₀ j₀)
  let θ := c / (scale G k * scale G l)
  suffices Red (θ * φ (contract E.lift (raw G (U F n) b r t (a-k-b) (a+b-l))))
      (test E V r t k l) by exact this.at_zero (by rw [z,map_zero,mul_zero])
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,map_sum,mul_sum,test]
  refine Red.sum fun p => Red.sum fun i => Red.sum fun q => Red.sum fun j => ?_
  rw [map_mul φ,show φ (E.lift p i q j) = cst K (E.lift p i q j) from lift_fixed _ _ _ _ _ _ _ _,
    mul_left_comm θ]
  simp only [mul_assoc]
  exact (Red.const _).mul (by
    simpa only [mul_assoc,E,θ,EvenStage.Data.along,EvenStage.Data.replaceLift,evenData] using raw_red G φ hs fs ft red (p,i) (q,j) b r t k l (by omega) (by omega))

theorem Tests.keys {E : EvenStage.Data K (2*a+1) (2*d)} {J : EvenStage.Coeff K a d L}
    (z : Tests E L (fun u s v y => (u+v)*(s+y)*EvenStage.eval J u s v y)) :
    E.Keys 1 J := by
  intro b hb r t k l hr ht hk hl
  rw [← z b hb r t k l hr ht hk hl]
  simp only [EvenStage.Data.key,EvenStage.Data.strip,EvenStage.moment,test,mon,mul_sum,
    CharTwo.sub_eq_add]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
  ring

#print axioms tests
#print axioms Tests.keys
end
end Harborth.BasePaper.Spoke.Keys
