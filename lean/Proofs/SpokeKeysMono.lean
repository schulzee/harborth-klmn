import SpokeKeysDefs
namespace Harborth.BasePaper.Spoke.Keys
open Harborth.ParallelSmallOdd Harborth.EvenStage Harborth.Paper1
open Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke.NoPole Coupled Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}

variable (G : Grid K (2*a+1) (2*d))
def first (p : Index a d h) (b r k : ℕ) : EdgeVec K (2*a+1) (2*d) :=
  fun i j => G.base i j * G.t j ^ r * G.s i ^ k * (G.t j + G.s i)^b * gg p (G.t j) (G.s i)

def second (p : Index a d h) (b t l : ℕ) : EdgeVec K (2*a+1) (2*d) :=
  fun i j => coupled G p t l b i j

lemma gg_eq (p : Index a d h) {x y : K} (nx : x ≠ 0) (ny : x+y ≠ 0) :
    gg p x y =
      x^(min p.j d + h - p.k) * y^(p.j-d) * (x+y)^p.k / (x+y)^h := by
  have cap := p.hk
  have e : x ^ (min p.j d + h - p.k) * x ^ p.k = x ^ min p.j d * x ^ h := by
    rw [← pow_add,← pow_add]; congr 1; omega
  rw [gg,show y/x + 1 = (x+y)/x by field_simp; ring]
  nth_rw 1 [show p.j = min p.j d + (p.j-d) by omega]
  rw [pow_add,div_pow,div_pow,div_pow]
  field_simp
  linear_combination - y^(p.j-d) * e

variable [CharP K 2] (ht : ∀ i, G.t i ≠ 0)
include ht

lemma omitted (p : Index a d h) {b : ℕ} (hp : h < p.k+b) (r k : ℕ) (i j) :
    first G p b r k i j =
      (den G.s i)⁻¹ * (den G.t j)⁻¹ * G.t j ^ (r + (min p.j d+h-p.k)) *
      G.s i ^ (k+(p.j-d)) * (G.t j+G.s i)^(p.k+b-h-1) := by
  have z := sum_ne G i j
  have e : (G.t j+G.s i)^(p.k+b-h-1) * (G.t j+G.s i)^h * (G.t j+G.s i) =
      (G.t j+G.s i)^p.k * (G.t j+G.s i)^b := by
    rw [← pow_add,← pow_succ,← pow_add]; congr 1; omega
  rw [first,Grid.base,gg_eq p (ht j) z,pow_add,pow_add]
  field_simp
  linear_combination - (den G.s i)⁻¹ * (den G.t j)⁻¹ * G.t j^r * G.s i^k *
    G.t j^(min p.j d+h-p.k) * G.s i^(p.j-d) * e

lemma retained (p : Index a d h) {b : ℕ} (hp : p.k+b ≤ h) (r k : ℕ) (i j) :
    first G p b r k i j = G.base i j *
      (G.t j ^ (r+b+min p.j d) * G.s i ^ (k+(p.j-d))) *
      (G.t j/(G.t j+G.s i))^(h-b-p.k) := by
  have z := sum_ne G i j
  rw [first,gg_eq p (ht j) z,
    show min p.j d+h-p.k = min p.j d + b + (h-b-p.k) by omega,
    show (G.t j + G.s i)^h = (G.t j + G.s i)^b * (G.t j + G.s i)^p.k *
      (G.t j + G.s i)^(h-b-p.k) by rw [← pow_add,← pow_add]; congr 1; omega]
  simp only [pow_add,div_pow]
  field_simp

#print axioms retained
end
end Harborth.BasePaper.Spoke.Keys
