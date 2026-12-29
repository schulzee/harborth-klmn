import PencilStars

/-! One grid return chain works at both orders. All powers are lifted
by keeping the allowed X powers and assigning the excess to Y. -/
namespace Harborth.ParallelSmallOdd
open Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K : Type} [Field K] {l m n d b : ℕ}

structure Grid (K : Type) [Field K] (l m : ℕ) where
  s : Fin l → K
  t : Fin m → K
  distinct : Function.Injective (Sum.elim s t)

namespace Grid

abbrev Term (l m : ℕ) := Fin l ⊕ Fin m
def w (G : Grid K l m) := Sum.elim G.s G.t
variable (G : Grid K l m)

lemma hs : Function.Injective G.s := fun i j e => Sum.inl.inj
  (G.distinct (show G.w (.inl i) = G.w (.inl j) from e))
lemma ht : Function.Injective G.t := fun i j e => Sum.inr.inj
  (G.distinct (show G.w (.inr i) = G.w (.inr j) from e))
lemma diff (i j) : G.s i ≠ G.t j := fun e =>
  Sum.inl_ne_inr (G.distinct (show G.w (.inl i) = G.w (.inr j) from e))

def lift (d j : ℕ) (t s : K) := t ^ min j d * s ^ (j-d)
def base (i j) := (den G.s i)⁻¹ * (den G.t j)⁻¹ * (G.t j + G.s i)⁻¹
def grid (d a r : ℕ) (i j) :=
  G.base i j * lift (d-1) a (G.t j) (G.s i) * lift d r (G.t j) (G.s i)
def spoke (a r : ℕ) (u : Term l m) := (den G.w u)⁻¹ * G.w u ^ a * G.w u ^ r
def chain (d a r : ℕ) (k : Fin n) : Edge l m n → K
  | .inl (i,j) => G.grid d a r i j
  | .inr (.inl (j,q)) => if q = k then G.spoke a r (.inr j) else 0
  | .inr (.inr (q,i)) => if q = k then G.spoke a r (.inl i) else 0

variable [CharP K 2]
lemma extra {x : Fin n → K} (hx : Function.Injective x) (y : K)
    (hy : ∀ i, x i ≠ y) (k : ℕ) (hk : k < n) :
    (∑ i, (den x i)⁻¹ * (x i + y)⁻¹ * x i ^ k) =
      (∏ i, (y+x i))⁻¹ * y ^ k := by
  let u : Unit → K := fun _ => y
  have e : Function.Injective (Sum.elim x u) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hx h)
    · exact (hy i h).elim
    · exact (hy j h.symm).elim
    · rfl
  have h := Harborth.BasePaper.Pencil.moment _ e k (by simp; omega)
  rw [Fintype.sum_sum_type] at h
  have du : den u () = 1 := by simp [den_full]
  rw [← CharTwo.sub_eq_add] at h
  simpa only [denL,denR,Fintype.sum_unique,Fintype.prod_unique,du,
    mul_one,Sum.elim_inl,Sum.elim_inr,u,mul_inv] using sub_eq_zero.mp h

lemma row_sum (hd : 0 < d) (hm : m = 2*d) (a r : ℕ) (i : Fin l) :
    ∑ j, G.grid d a r i j = G.spoke a r (.inl i) := by
  have e := extra G.ht (G.s i) (fun j => (G.diff i j).symm)
    (min a (d-1) + min r d) (by omega)
  unfold grid base lift spoke w
  rw [denL,Sum.elim_inl,mul_inv]
  calc
    _ = (den G.s i)⁻¹ * (G.s i ^ (a-(d-1)) * G.s i ^ (r-d)) *
        ∑ j, (den G.t j)⁻¹ * (G.t j + G.s i)⁻¹ * G.t j ^ (min a (d-1) + min r d) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_add]; ring
    _ = _ := by
      rw [e,pow_add]
      conv_rhs =>
        rw [show a = min a (d-1)+(a-(d-1)) by omega,show r = min r d+(r-d) by omega,pow_add,pow_add]
      ring

lemma col_sum (a r : ℕ) (j : Fin m) (h : a-(d-1)+(r-d) < l) :
    ∑ i, G.grid d a r i j = G.spoke a r (.inr j) := by
  have e := extra G.hs (G.t j) (fun i => G.diff i j) _ h
  unfold grid base lift spoke w
  rw [denR,Sum.elim_inr,mul_inv]
  calc
    _ = (den G.t j)⁻¹ * (G.t j ^ min a (d-1) * G.t j ^ min r d) *
        ∑ i, (den G.s i)⁻¹ * (G.s i + G.t j)⁻¹ * G.s i ^ (a-(d-1)+(r-d)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_add,add_comm (G.t j)]; ring
    _ = _ := by
      rw [e,pow_add]
      conv_rhs =>
        rw [show a = min a (d-1)+(a-(d-1)) by omega,show r = min r d+(r-d) by omega,pow_add,pow_add]
      ring

theorem cycle (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    (a : Fin (b+1)) (r : Fin (b+2)) (k : Fin n) :
    Harborth.Ribbon.cycle Harborth.BasePaper.PL.first Harborth.BasePaper.PL.lastV
      (G.chain d a.val r.val k) := by
  apply cycle_of_stars
  · intro i
    simp only [Fintype.sum_sum_type,starA,Sum.elim_inl,Sum.elim_inr,chain]
    rw [G.row_sum hd hm]
    simp [CharTwo.add_self_eq_zero]
  · intro j
    simp only [Fintype.sum_sum_type,starB,Sum.elim_inl,Sum.elim_inr,chain]
    rw [G.col_sum _ _ _ (by omega)]
    simp [CharTwo.add_self_eq_zero]
  · intro q
    by_cases eq : q = k
    · have e := Harborth.BasePaper.Pencil.moment _ G.distinct (a.val + r.val) (by simp; omega)
      rw [Fintype.sum_sum_type] at e
      simpa only [Fintype.sum_sum_type,starC,Sum.elim_inl,Sum.elim_inr,chain,eq,if_true,
        spoke,w,pow_add,mul_assoc] using e
    · simp [Fintype.sum_sum_type,starC,chain,eq]

#print axioms cycle
end Grid
end
end Harborth.ParallelSmallOdd
