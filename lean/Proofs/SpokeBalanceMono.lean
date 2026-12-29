import SpokeBasisPoly
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Finset
noncomputable section
variable {a d h n : ℕ} {K : Type} [Field K] [CharP K 2]

lemma mixed_moment (x : Fin n → K) (inj : Function.Injective x) (y : K)
    (r b : ℕ) (bound : r + b + 2 ≤ n) :
    ∑ i, (den x i)⁻¹ * x i ^ r * (x i + y)^b = 0 := by
  induction b generalizing r with
  | zero => simpa using Pencil.moment x inj r (by simp; omega)
  | succ b ih =>
    have eq (i) : (den x i)⁻¹ * x i ^ r * (x i + y)^(b+1) =
        (den x i)⁻¹ * x i ^ (r+1) * (x i + y)^b +
        (den x i)⁻¹ * x i ^ r * (x i + y)^b * y := by ring
    simp_rw [eq,sum_add_distrib,← sum_mul,ih (r+1) (by omega),ih r (by omega)]
    simp

omit [CharP K 2] in
lemma gg_mono (q : Index a d h) (hq : h ≤ q.k)
    {x y : K} (nx : x ≠ 0) (ny : x+y ≠ 0) :
    gg q x y = x^(min q.j d - (q.k-h)) * y^(q.j-d) * (x+y)^(q.k-h) := by
  have r : q.j = min q.j d - (q.k-h) + (q.j-d) + (q.k-h) := by have := q.hk; omega
  unfold gg
  rw [show y/x + 1 = (x+y)/x by field_simp; ring]
  nth_rw 1 [r]
  rw [show q.k = q.k-h + h by omega]
  simp only [Nat.add_sub_cancel,pow_add,div_pow]
  field_simp

variable (G : Grid K (2*a+1) (2*d))
lemma sum_ne (i j) : G.t j + G.s i ≠ 0 := by
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr (G.diff i j).symm

def shifted (q : Index a d h) (β e : ℕ) (i j) :=
  G.base i j * Grid.lift (d-1) β (G.t j) (G.s i) *
    (G.t j / (G.t j + G.s i))^e * gg q (G.t j) (G.s i)

def coupled (q : Index a d h) (bx by' b : ℕ) (i j) :=
  G.base i j * (G.t j ^ bx * G.s i ^ by') *
    gg q (G.t j) (G.s i) / (G.t j + G.s i)^b

lemma shifted_eq (q : Index a d h) (β e : ℕ) (hq : h+e = q.k)
    (ht : ∀ j, G.t j ≠ 0) (i j) : shifted G q β e i j = G.grid d β q.j i j := by
  have z := sum_ne G i j
  have u : q.k-h = e := by omega
  have v : min q.j d - e + e = min q.j d := by have := q.hk; omega
  rw [shifted,gg_mono q (by omega) (ht j) z,u,div_pow,Grid.grid]
  unfold Grid.lift
  calc
    _ = G.base i j * (G.t j ^ min β (d-1) * G.s i ^ (β-(d-1))) *
        (G.t j ^ (min q.j d - e + e) * G.s i ^ (q.j-d)) := by rw [pow_add]; field_simp
    _ = _ := by rw [v]

omit [CharP K 2] in
lemma shift_coupled (q : Index a d h) (β e : ℕ) (i j) :
    shifted G q β e i j = coupled G q (min β (d-1)+e) (β-(d-1)) e i j := by
  unfold shifted coupled Grid.lift
  rw [pow_add,div_pow]
  simp only [div_eq_mul_inv]
  ring

end
end Harborth.BasePaper.Spoke
