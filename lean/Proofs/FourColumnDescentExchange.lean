import FourColumnDescentShape
import EvenStageExchange

namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole Harborth.EvenStage Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
  {u : Fin 4 → K} {s : Fin n → K} {J : Tensor K a 2} {R : Pairing K n 4}

def star (R : Pairing K n 4) (k : Fin 4) : Pairing K n 4 := fun r _ t j => R r k t j
def rev (R : Pairing K n 4) : Pairing K n 4 := fun r i t j => R t j r i
def pair (R : Pairing K n 4) : Pairing K n 4 →ₗ[K] K where
  toFun Z := ∑ r, ∑ i, ∑ t, ∑ j, R r i t j * Z r i t j
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def product (A B : EdgeVec K n 4) : Pairing K n 4 := fun r i t j => A r i * B t j

def table (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2)
    (p q e h : ℕ) : Pairing K n 4 := fun r i t j =>
  mon s u p e r i * mon s u q h t j * atGrid s u J r i t j

lemma table_sum (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2) (p q e h : ℕ) :
    table s u J p q e h = ∑ f, ∑ g, ∑ x, ∑ y, J f g x y •
      product (mon s u (p+f.val) (e+x.val)) (mon s u (q+g.val) (h+y.val)) := by
  funext r i t j
  simp only [table,atGrid,sample,map_sum,map_smul,smul_eq_mul,ev_apply,evalBiv,
    Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,product,mon,pow_add]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pair_prod (R : Pairing K n 4) (A B : EdgeVec K n 4) :
    pair R (product A B) = bil R A B := by
  simp only [pair,product,LinearMap.coe_mk,AddHom.coe_mk,bil,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pair_rev (R Z : Pairing K n 4) : pair (rev R) Z = pair R (rev Z) := by
  simp only [pair,rev,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm_cycle]

lemma lift_star (R : Pairing K n 4) (b : Fin n) (k : Fin 4)
    (A B : EdgeVec K n 4) (v : ∀ i, ∑ r, A r i = 0) :
    bil (lift R (root b k)) A B = bil (star R k) A B := by
  simp only [bil,lift_root,star,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_add,mul_sub]
  have z (f : Fin 4 → K) : (∑ r, ∑ i, A r i * f i) = 0 := by
    rw [Finset.sum_comm]; simp [← Finset.sum_mul,v]
  rw [z,z,sub_zero,add_zero]

lemma vertical {e : ℕ} (hs : Function.Injective s) (u : Fin 4 → K) (p : ℕ) (h : e+2 ≤ n)
    (i : Fin 4) : ∑ r, mon s u p e r i = 0 := by
  have z : ∑ r, lagrangeWeight s r * s r ^ e = 0 := by
    simpa using sum_lagrange_eq_zero hs (by omega) (P := Polynomial.X ^ e)
      (by rw [Polynomial.natDegree_X_pow]; omega)
  simp only [mon,← Finset.sum_mul,z,zero_mul]

lemma exchange (hn : n=2*a+1) (hs : Function.Injective s) (hu : Function.Injective u)
    (adj : Adjacency R) (ho : orthogonal R) (k : Fin 4) (low : Low J)
    (p q e h : ℕ) (pq : p+q ≤ 3) (he : e < a) (hh : h < a) :
    pair R (table s u J p q e h) = pair (star R k) (table s u J p q e h) +
      pair (rev (star R k)) (table s u J p q e h) := by
  let b : Fin n := ⟨0,by omega⟩
  simp only [table_sum,map_sum,map_smul,smul_eq_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases high : 2 < f.val + g.val
  · simp [low f g high]
  rw [← mul_add,pair_rev,show ∀ A B : EdgeVec K n 4, rev (product A B) = product B A by
    intro A B; funext r i t j; exact mul_comm _ _,pair_prod,pair_prod,pair_prod]
  apply congrArg
  let A := mon s u (p+f.val) (e+x.val)
  let B := mon s u (q+g.val) (h+y.val)
  have z : bil R A B = bil (lift R (root b k)) A B + bil (lift R (root b k)) B A := by
    by_cases small : p+f.val+2 ≤ 4
    · have cy : cyclic A := mon_cyclic hs hu small (by omega)
      rw [lift_left (path_root b k) _ _ cy,zero_add,lift_right ho (path_root b k) _ _ cy,
        flip_cycle adj _ _ cy]
    · have cy : cyclic B := mon_cyclic hs hu (by omega) (by omega)
      rw [lift_right ho (path_root b k) _ _ cy,lift_left (path_root b k) _ _ cy,add_zero]
  unfold A B at z
  rw [lift_star _ _ _ _ _ (vertical hs u _ (by omega)),
    lift_star _ _ _ _ _ (vertical hs u _ (by omega))] at z
  exact z
end
end Harborth.FourColumn
