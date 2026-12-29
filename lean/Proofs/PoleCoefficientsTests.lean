import PoleCoefficientsShift
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K E : Type} [Field K] [Field E] {a d L : ℕ}

abbrev Ix (a d : ℕ) := Fin (2*a+1) × Fin (2*a+1) × Fin (2*d) × Fin (2*d)

def observe (D : Data K (2*a+1) (2*d)) (ψ : K →+* E) (W : Func E) (z : Ix a d) :=
  W (ψ (D.u z.2.2.1)) (ψ (D.x z.1)) (ψ (D.u z.2.2.2)) (ψ (D.x z.2.1))

variable (D : Data K (2*a+1) (2*d))

def coeff (r t : ℕ) (z : Ix a d) :=
  lagrangeWeight D.x z.1 * lagrangeWeight D.x z.2.1 * lagrangeWeight D.u z.2.2.1 *
    lagrangeWeight D.u z.2.2.2 * D.lift z.1 z.2.2.1 z.2.1 z.2.2.2 *
    (D.x z.1 - D.x z.2.1) * (D.u z.2.2.1 - D.u z.2.2.2) *
    D.u z.2.2.1 ^ r * D.u z.2.2.2 ^ t

def weight (r t k l : ℕ) (z : Ix a d) := coeff D r t z * D.x z.1 ^ k * D.x z.2.1 ^ l

def Check (L : ℕ) (ψ : K →+* E) (W : Func E) :=
  (∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true → observe D ψ W (p,q,i,j) = 0) ∧
  ∀ c ≤ L, ∀ r t k l : ℕ, r+c < d → t < d+c → k+c ≤ a → l ≤ a+c →
    ∑ z, ψ (weight D r t k l z) * observe D ψ W z = 0

lemma check_iff (W : Func K) : Check D L (RingHom.id K) W ↔ ZeroCross D W ∧ Tiers D L W := by
  have he (r t k l) : ∑ z, RingHom.id K (weight D r t k l z) * observe D (RingHom.id K) W z =
      raw D r t k l (fun u s v y => (u-v)*W u s v y) := by
    simp only [Ix,Fintype.sum_prod_type,weight,coeff,observe,RingHom.id_apply,raw,
      LinearMap.comp_apply,LinearMap.mul_apply',Data.quad,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.mul_apply,mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold Check
  simp_rw [he]
  rfl

lemma translate_moment {ι : Type} [Fintype ι] (x y : ι → E)
    (w : E) (k : ℕ) (h : ∀ i ≤ k, ∑ z, x z ^ i * y z = 0) :
    ∑ z, (x z + w) ^ k * y z = 0 := by
  simp only [add_pow,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hz := h i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← mul_zero (w^(k-i) * k.choose i),← hz,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def shifted (φ : K →+* E) (w : E) (J : Coeff K a d L) :=
  shiftRows w (eval (fun z => φ (J z)))

lemma shifted_value (φ ψ : K →+* E) (w : E) (hx : ∀ p, φ (D.x p) = ψ (D.x p) + w)
    (hu : ∀ j, φ (D.u j) = ψ (D.u j)) (J : Coeff K a d L) (z : Ix a d) :
    observe D ψ (shifted φ w J) z = φ (observe D (RingHom.id K) (eval J) z) := by
  simp only [observe,shifted,shiftRows,eval,alt,term,map_sum,map_sub,map_mul,map_pow,
    RingHom.id_apply,hx,hu]

lemma shift_check (φ ψ : K →+* E) (w : E) (hx : ∀ p, φ (D.x p) = ψ (D.x p) + w)
    (hu : ∀ j, φ (D.u j) = ψ (D.u j))
    (hl : ∀ p i q j, φ (D.lift p i q j) = ψ (D.lift p i q j))
    (J : Coeff K a d L) (hJ : J ∈ D.space a d L 1) :
    Check D L ψ (shifted φ w J) := by
  have h := (check_iff D (L:=L) (eval J)).mpr ⟨hJ.1,tiers_eval D hJ.2⟩
  constructor
  · intro p i q j hp hi b
    rw [shifted_value D φ ψ w hx hu,h.1 p i q j hp hi b,map_zero]
  intro c hc r t k l hr ht hk hy
  let X := fun z : Ix a d => φ (D.x z.1)
  let Y := fun z : Ix a d => φ (D.x z.2.1)
  let Z := fun z : Ix a d => ψ (coeff D r t z) * observe D ψ (shifted φ w J) z
  have cw (z) : φ (coeff D r t z) = ψ (coeff D r t z) := by
    simp only [coeff,lagrangeWeight,map_mul,map_inv₀,map_prod,map_sub,map_pow,hx,hu,hl,
      add_sub_add_right_eq_sub]
  have hm (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ l) :
      ∑ z, Y z ^ j * (X z ^ i * Z z) = 0 := by
    have e := congrArg φ (h.2 c hc r t i j hr ht (by omega) (by omega))
    simp only [RingHom.id_apply,map_sum,map_zero,weight,map_mul,map_pow,cw] at e
    refine Eq.trans ?_ e
    refine sum_congr rfl fun z _ => ?_
    unfold X Y Z
    rw [shifted_value D φ ψ w hx hu]; ring
  have eq := translate_moment X (fun z => (Y z + -w)^l * Z z) (-w) k (by
    intro i hi
    have zz := translate_moment Y (fun z => X z ^ i * Z z) (-w) l (hm i hi)
    refine Eq.trans ?_ zz
    exact sum_congr rfl fun z _ => by ring)
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z _ => ?_
  simp only [X,Y,Z,hx,weight,map_mul,map_pow,add_neg_cancel_right]
  ring
end
end Harborth.PoleCoefficients
