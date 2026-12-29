import SevenRowDefs
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d i : ℕ}
set_option maxHeartbeats 2200000
variable (D : Data K 7 (2*d)) (r : Fin 7) (t : Fin (2*d))
variable {J : Coeff K 3 d 2} {W : Raw K d}

def mult (p q k l : ℕ) (W : Func K) : Func K :=
  fun u s v y => (u+v) * W u s v y * u^p * v^q * s^k * y^l

lemma mult_term (p q k l : ℕ) (a b : Slot 3 d 2) :
    mult p q k l (fun u s v y : K => term a u s * term b v y) =
      mono (a.1.val+p+1) (a.2.val+k) (b.1.val+q) (b.2.val+l) +
      mono (a.1.val+p) (a.2.val+k) (b.1.val+q+1) (b.2.val+l) := by
  funext u s v y
  simp only [mult,term,Pi.add_apply,mono,pow_add,pow_one]
  ring

lemma cyclic_term {a b : Slot 3 d 2} (cap : a.1.val < d ∧ a.2.val+i ≤ 4)
    {p k : ℕ} (q l : ℕ) (hp : p+2 ≤ d) (hk : k ≤ 1+i) :
    D.quad (lift D.matrix (root r t)) (mult p q k l (fun u s v y => term a u s * term b v y)) = 0 := by
  rw [mult_term,map_add,D.quad_mono,D.quad_mono,Data.prodTest,Data.prodTest,
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),zero_add]

lemma cyclic_E (cap : CapsAt i J) {p k : ℕ} (q l : ℕ) (hp : p+2 ≤ d) (hk : k ≤ 1+i) :
    E (D.along (root r t)) (eval J) p q k l = 0 := by
  change D.quad (lift D.matrix (root r t)) (mult p q k l (eval J)) = 0
  have ex : mult p q k l (eval J) = ∑ z, J z •
      (mult p q k l (fun u s v y => term z.val.1 u s * term z.val.2 v y) -
       mult p q k l (fun u s v y => term z.val.2 u s * term z.val.1 v y)) := by
    funext u s v y
    simp only [mult,eval,alt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [ex,map_sum]
  refine sum_eq_zero fun z _ => ?_
  by_cases e : J z = 0
  · simp [e]
  have hz := cap z e
  unfold capSlot at hz
  rw [map_smul,map_sub,cyclic_term D r t (i:=i) (by omega) q l hp hk,
    cyclic_term D r t (i:=i) (by omega) q l hp hk,sub_zero,smul_zero]

variable [CharP K 2]

omit [CharP K 2] in
lemma shift_E (P Q : Func K) (div : ∀ u s v y, P u s v y = (s+y) * Q u s v y)
    (p q k l : ℕ) :
    E D P p q k l = E D Q p q (k+1) l + E D Q p q k (l+1) := by
  simp only [E,← map_add]
  congr 1
  funext u s v y
  simp only [div,Pi.add_apply,pow_succ]
  ring

lemma key_E (J : Coeff K 3 d 2) (p q k l : ℕ) :
    D.key J p q k l = E D (eval J) p q (k+1) l + E D (eval J) p q k (l+1) := by
  simp only [E,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,Data.key,moment,Data.strip,
    mul_sum,← sum_add_distrib,CharTwo.sub_eq_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma key_div (P Q : Coeff K 3 d 2)
    (div : ∀ u s v y, eval P u s v y = (s+y) * eval Q u s v y) (p q k l : ℕ) :
    D.key Q p q k l = E D (eval P) p q k l := by
  rw [key_E,shift_E D _ _ div]

lemma small_start (cap : CapsAt 0 J) (keys : (D.along (root r t)).Keys 1 J) :
    Small (D.along (root r t)) (eval J) := by
  intro p q k l hp hq hk hl
  have two (l : ℕ) (hl : l ≤ 4) : E (D.along (root r t)) (eval J) p q 2 l = 0 := by
    have e := keys 1 (by decide) p q 1 l (by omega) (by omega) (by omega) (by omega)
    rw [key_E,cyclic_E D r t cap (k:=1) _ _ hp (by omega),add_zero] at e
    exact e
  by_cases low : k ≤ 1
  · exact cyclic_E D r t cap q l hp low
  interval_cases k
  · exact two l (by omega)
  have e := keys 0 (by decide) p q 2 l (by omega) (by omega) (by omega) (by omega)
  rw [key_E,two _ (by omega),add_zero] at e
  exact e

omit [CharP K 2] in
lemma small_next {P : Coeff K 3 d 2} (cap : CapsAt (i+1) J)
    (div : ∀ u s v y, eval P u s v y = (s+y) * eval J u s v y)
    (sm : Small (D.along (root r t)) (eval P)) :
    Small (D.along (root r t)) (eval J) := by
  intro p q k l hp hq hk hl
  by_cases low : k ≤ 1+(i+1)
  · exact cyclic_E D r t cap q l hp low
  have e := sm p q 2 l hp hq (by omega) hl
  rw [shift_E _ _ _ div,cyclic_E D r t cap (k:=2) _ _ hp (by omega),add_zero] at e
  rw [show k=3 by omega]
  exact e
end
end Harborth.BasePaper.Spoke.Seven
