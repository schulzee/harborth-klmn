import SpokeDeltaPrimitive
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}


lemma pow_complement {x : Fr K} (hx : x ≠ 0) (p : Fin (d+1)) :
    x^d * x⁻¹^p.val = x^p.rev.val := by
  have e : d = p.rev.val + p.val := by simp [Fin.rev]; omega
  rw [show x^d = x^p.rev.val * x^p.val from by rw [← pow_add]; exact congrArg _ e,
    mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]

lemma pow_coord {t u : K} (hu : u ≠ 0) (ht : φ t = (δ K * cst K u)⁻¹) (p : Fin (d+1)) :
    Red ((cst K u)^d * (δ K * φ t)^p.val) (u^p.rev.val) := by
  rw [ht,mul_inv,← mul_assoc,mul_inv_cancel₀ δ_ne,one_mul,
    pow_complement ((map_ne_zero_iff _ (cst K).injective).mpr hu)]
  exact (Red.const u).pow _

variable {φ}
lemma Prim.evaluate (b : Prim φ z U V) (x y t Y u : K) (hu : u ≠ 0)
    (ht : φ t = (δ K * cst K u)⁻¹) (hY : φ Y = cst K Y)
    (D : Fr K) (f : Fin (d+1) → Fin (a+1) → K)
    (hf : ∀ p i, Red (D * (δ K * φ x)^p.val * (φ y)^i.val) (f p i)) :
    Red (z * D * cst K u ^ d * φ (ev _ y Y (sample U x t)))
    (∑ p : Fin (d+1), ∑ q : Fin (d+1), ∑ i, ∑ j,
      f p i * u ^ q.rev.val * V p.rev q.rev i j * Y^j.val) := by
  rw [expand]
  simp only [map_sum,mul_sum,map_mul,map_pow,hY]
  refine Red.sum fun p => Red.sum fun q => Red.sum fun i => Red.sum fun j => ?_
  have h := (((hf p i).mul (pow_coord φ hu ht q)).mul (b p q i j)).mul ((Red.const Y).pow j.val)
  convert h using 1
  rw [mul_pow,mul_pow]
  have hδ := δ_ne (K:=K)
  field_simp


lemma Prim.grid (b : Prim φ z U V) (x y t Y u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : φ x = (δ K * cst K u)⁻¹) (ht : φ t = (δ K * cst K v)⁻¹)
    (hy : φ y = cst K y) (hY : φ Y = cst K Y) (zero : ev _ y Y (sample U x t) = 0) :
    ev _ y Y (sample V u v) = 0 := by
  have h := b.evaluate x y t Y v hv ht hY (cst K u ^ d)
    (fun p i => u ^ p.rev.val * y ^ i.val) (by
      intro p i; rw [hy]; exact (pow_coord φ hu hx p).mul ((Red.const y).pow _))
  have r := h.at_zero (by rw [zero,map_zero,mul_zero])
  rw [expand]
  rw [← reverse_sum]
  refine Eq.trans ?_ r
  refine sum_congr rfl fun p _ => ?_
  rw [← reverse_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Prim.horizontal (b : Prim φ z U V) (x t Y u : K) (hu : u ≠ 0)
    (ht : φ t = (δ K * cst K u)⁻¹) (hx : φ x = cst K x) (hY : φ Y = cst K Y) :
    Red (z * cst K u ^ d * φ (ev _ x Y (sample U x t))) (ev _ x Y (top V u)) := by
  have h := b.evaluate x x t Y u hu ht hY 1 (fun p i => (0:K)^p.val * x ^ i.val) (by
    intro p i
    rw [one_mul,hx]
    simpa only [zero_mul] using ((Red.var.mul (Red.const x)).pow p.val).mul ((Red.const x).pow i.val))
  rw [mul_one,sum_eq_single_of_mem 0 (mem_univ _)] at h
  · unfold top
    rw [← reverse_sum]
    simp only [map_sum,map_smul,smul_eq_mul,ev_apply,evalBiv,mul_sum] at h ⊢
    convert h using 1
    exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by simp; ring
  · intro p _ hp
    simp [zero_pow (show p.val ≠ 0 from fun e => hp (Fin.ext e))]

#print axioms Prim.horizontal
end
end Harborth.BasePaper.Spoke.NoPole
