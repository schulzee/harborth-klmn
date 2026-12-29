import SpokeBasis
namespace Harborth.BasePaper.Spoke
open Pencil Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def Index.lower (i : Index a d h) (n : ℕ) : Index a d h :=
  ⟨i.j,min n i.k,i.hj,by have := i.hk; omega⟩

@[simp] theorem Index.self (i : Index a d h) : i.lower i.k = i := by
  ext <;> simp [lower]

def changeRow (ε : K) : (Index a d h → K) →ₗ[K] (Index a d h → K) where
  toFun x i := ∑ n ∈ range (i.k+1), (i.k.choose n : K) * ε ^ min n h * x (i.lower n)
  map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros; funext
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl; intros; ring

theorem change_inj {ε : K} (he : ε ≠ 0) :
    Function.Injective (changeRow (a:=a) (d:=d) (h:=h) ε) := by
  intro x y eq
  funext i
  induction i using (measure Index.k).wf.induction with
  | h i ih =>
    have z := congrFun eq i
    simp only [changeRow,LinearMap.coe_mk,AddHom.coe_mk,sum_range_succ,
      Nat.choose_self,Nat.cast_one,one_mul,Index.self] at z
    have a : ∀ n ∈ range i.k, x (i.lower n) = y (i.lower n) := by
      intro n hn
      apply ih
      change min n i.k < i.k
      exact lt_of_le_of_lt (min_le_left ..) (mem_range.mp hn)
    have t : (∑ n ∈ range i.k, (i.k.choose n : K) * ε ^ min n h * x (i.lower n)) =
        ∑ n ∈ range i.k, (i.k.choose n : K) * ε ^ min n h * y (i.lower n) :=
      sum_congr rfl fun n hn => by rw [a n hn]
    rw [t] at z
    exact mul_left_cancel₀ (pow_ne_zero _ he) (add_left_cancel z)

def basisEquiv {ε : K} (he : ε ≠ 0) :
    (Index a d h → K) ≃ₗ[K] (Index a d h → K) :=
  LinearEquiv.ofBijective (changeRow ε) ⟨change_inj he, LinearMap.injective_iff_surjective.mp (change_inj he)⟩

def basis (ε x y : K) (i : Index a d h) : K :=
  x ^ (h+i.j) * (y/x) ^ (i.j-d) * (y/x + 1) ^ i.k / ε ^ min i.k h

theorem mon_eq (x y : K) (hx : x ≠ 0) (i : Index a d h) :
    x ^ r i.mon * y ^ s i.mon = x ^ (h+i.j) * (y/x) ^ (i.j-d+i.k) := by
  have hl : i.j-d+i.k ≤ h+i.j := by have := i.hk; omega
  change x ^ (h+i.j-(i.j-d+i.k)) * y ^ (i.j-d+i.k) = _
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hx),mul_right_comm,
    ← pow_add,Nat.sub_add_cancel hl]

theorem triangular [CharP K 2] {ε : K} (he : ε ≠ 0) (x y : K) (hx : x ≠ 0) (i : Index a d h) :
    (basisEquiv he (basis ε x y)) i = x ^ r i.mon * y ^ s i.mon := by
  change (∑ n ∈ range (i.k+1), (i.k.choose n : K) * ε ^ min n h * basis ε x y (i.lower n)) = _
  rw [mon_eq x y hx i,pow_add (y/x),← mul_assoc]
  have eq : y / x = (y/x + 1) + 1 := by
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  conv => rhs; right; lhs; rw [eq]
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro n hn
  have le := Nat.le_of_lt_succ (mem_range.mp hn)
  simp only [basis,Index.lower,min_eq_left le,one_pow,mul_one]
  field_simp
#print axioms triangular
end
end Harborth.BasePaper.Spoke
