import SpokeKeysMono
import SpokeEvenPairing
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

variable [CharP K 2] (G : Grid K (2*a+1) (2*d))
    (ht : ∀ i, G.t i ≠ 0)

include ht in
theorem omitted_cycle (p : Index a d h) {b r k : ℕ} (hp : h < p.k+b)
    (hr : r+b < d) (hk : k+b ≤ a) : cyclic (first G p b r k) := by
  constructor
  · intro i
    have e := mixed_moment G.t G.ht (G.s i) (r + (min p.j d+h-p.k)) (p.k+b-h-1)
      (by have := p.hk; omega)
    rw [← mul_zero ((den G.s i)⁻¹ * G.s i^(k+(p.j-d))),← e,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [omitted G ht p hp]; ring
  · intro j
    have e := mixed_moment G.s G.hs (G.t j) (k+(p.j-d)) (p.k+b-h-1)
      (by have := p.hk; omega)
    rw [← mul_zero ((den G.t j)⁻¹ * G.t j ^ (r + (min p.j d+h-p.k))),← e,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [omitted G ht p hp,add_comm (G.s i) (G.t j)]; ring

include ht in
theorem second_cycle (q : Index a d h) {b t l : ℕ} (hq : h+b < q.k)
    (ht' : t < d+b) (hl : l ≤ a+b) : cyclic (second G q b t l) :=
  ⟨coupled_row G q t l b ht' hl hq ht,coupled_col G q t l b ht' hl hq ht⟩

def contract (B : Pairing K (2*a+1) (2*d)) : (Cell a d → Cell a d → K) →ₗ[K] K where
  toFun M := ∑ x, ∑ y, B x.1 x.2 y.1 y.2 * M x y
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [CharP K 2] in
lemma contract_bil (B : Pairing K (2*a+1) (2*d)) (A C : EdgeVec K (2*a+1) (2*d)) :
    contract B (fun x y => A x.1 x.2 * C y.1 y.2) = bil B A C := by
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,bil,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def raw (A : MatrixU K a d h) (b r t k l : ℕ) (x y : Cell a d) :=
  (G.base x.1 x.2 * G.t x.2 ^ r * G.s x.1 ^ k * (G.t x.2 + G.s x.1)^b) *
    (G.base y.1 y.2 * G.t y.2 ^ t * G.s y.1 ^ l / (G.t y.2 + G.s y.1)^b) *
    gridVal A (G.t x.2) (G.s x.1) (G.t y.2) (G.s y.1)

omit [CharP K 2] in
lemma raw_eq (A : MatrixU K a d h) (b r t k l : ℕ) :
    raw G A b r t k l = ∑ p, ∑ q, A p q •
      (fun x y : Cell a d => first G p b r k x.1 x.2 * second G q b t l y.1 y.2) := by
  funext x y
  simp only [raw,gridVal,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [first,second,coupled,div_eq_mul_inv]; ring

#print axioms omitted_cycle
end
end Harborth.BasePaper.Spoke.Keys
