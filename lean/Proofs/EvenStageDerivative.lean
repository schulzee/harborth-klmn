import EvenStageAxis

/-! Card 202, Lemma 5(a). The derivative step from the initial square to
the tests at k≤a,l<a, followed by the endpoint shift. The bit and J
are included in each input array before squaring. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {m n k l p q : ℕ} {x : Fin m → K} {u : Fin n → K}

abbrev RowArray (K : Type) (m n : ℕ) := Fin m → Fin n → Fin n → K
abbrev EdgeArray (K : Type) (m n : ℕ) := Fin m → Fin m → Fin n → Fin n → K

def rawS (x : Fin m → K) (u : Fin n → K) (R : RowArray K m n) :=
  ∑ i, ∑ b, ∑ c, factor x i i * factor u b c * (R i b c)^2

def rawZ (x : Fin m → K) (u : Fin n → K) (R : RowArray K m n) (p q t : ℕ) :=
  ∑ i, ∑ b, ∑ c, powerWeight u b c p q * (lagWt x i ^ 2 * x i ^ t * R i b c)

def rawF (x : Fin m → K) (u : Fin n → K) (Y : EdgeArray K m n) (p q k l : ℕ) :=
  ∑ i, ∑ j, ∑ b, ∑ c,
    powerWeight u b c p q * (powerWeight x i j k l * Y i j b c)

def initialSquare (x : Fin m → K) (u : Fin n → K) (Y : EdgeArray K m n) :=
  ∑ i, ∑ j, ∑ b, ∑ c, (factor x i j * factor u b c * (Y i j b c)^2 +
    factor x i j * factor u c b * (Y i j b c)^2)

variable [CharP K 2]

lemma square_injective {r s : K} (e : r^2 = s^2) : r = s := by
  have z : (r-s)^2 = 0 := by
    rw [char2_sub_eq_add,CharTwo.add_sq,e,char2_add_self]
  exact sub_eq_zero.mp (by by_contra h; exact pow_ne_zero 2 h z)

lemma paired (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k ≤ m) (hl : 2*l+1 < m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (i j : Fin m) (b c : Fin n) (y : K) :
    B.E (B.D (A.E (A.D (factor x i j * factor u b c * y^2)))) =
      (powerWeight u b c p q * (powerWeight x i j k l * y))^2 := by
  rw [A.with_factor hx hk hl,B.D.leibniz,deriv_square,smul_zero,zero_add,
    smul_eq_mul,B.E.leibniz,deriv_square,B.eval hu hp hq,smul_zero,add_zero,smul_eq_mul]
  ring

lemma diff_rawS (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k ≤ m) (hl : 2*l+1 < m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (R : RowArray K m n) :
    B.E (B.D (A.E (A.D (rawS x u R)))) = rawZ x u R p q (k+l) ^ 2 := by
  simp only [rawS,rawZ,map_sum,paired A B hx hu hk hl hp hq,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  unfold powerWeight
  rw [pow_add]; ring

lemma diff_initialSquare (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k ≤ m) (hl : 2*l+1 < m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (Y : EdgeArray K m n) :
    B.E (B.D (A.E (A.D (initialSquare x u Y)))) =
      (rawF x u Y p q k l + rawF x u Y q p k l) ^ 2 := by
  have flip (c b) : powerWeight u c b p q = powerWeight u b c q p := by
    unfold powerWeight; ring
  simp only [initialSquare,rawF,map_sum,map_add,paired A B hx hu hk hl hp hq,
    CharTwo.add_sq,CharTwo.sum_sq,Finset.sum_add_distrib,flip]

theorem initial_derivatives (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k ≤ m) (hl : 2*l+1 < m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (R : RowArray K m n) (Y : EdgeArray K m n)
    (e : rawS x u R = initialSquare x u Y) :
    rawZ x u R p q (k+l) = rawF x u Y p q k l + rawF x u Y q p k l := by
  apply square_injective
  rw [← diff_rawS A B hx hu hk hl hp hq,e,diff_initialSquare A B hx hu hk hl hp hq]

#print axioms initial_derivatives
end
end Harborth.EvenStage

