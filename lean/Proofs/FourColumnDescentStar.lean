import FourColumnDescentExchange
import FourColumnDescentDivide

namespace Harborth.FourColumn
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole Harborth.EvenStage Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
  {u : Fin 4 → K} {s : Fin n → K} {J : Tensor K a 2} {R : Pairing K n 4} {k : Fin 4}

def contracted (s : Fin n → K) (u : Fin 4 → K) (J : Tensor K a 2)
    (p : ℕ) (r : Fin n) (j : Fin 4) (t : Fin n) :=
  ∑ i, wt u p i * atGrid s u J r i t j

lemma star_contract (s : Fin n → K) (u : Fin 4 → K) (R : Pairing K n 4)
    (k : Fin 4) (J : Tensor K a 2) (p q e h : ℕ) :
    pair (star R k) (table s u J p q e h) = L s u R k (contracted s u J p) q e h := by
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,star,table,mon,L,contracted,wt,
    Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext r; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma contract2 (s : Fin n → K) (hu : Function.Injective u) (h : Low J)
    (r : Fin n) (j : Fin 4) (t : Fin n) :
    contracted s u J 2 r j t = midJ s u J r j t +
      (∑ i, wt u 2 i * u i ^ 2) * topH s J r t := by
  let B := ev _ (s r) (s t) (J 0 0) + u j * ev _ (s r) (s t) (J 0 1) +
    u j^2 * ev _ (s r) (s t) (J 0 2)
  have e : contracted s u J 2 r j t =
      (∑ i, wt u 2 i * u i ^ 0) * B + (∑ i, wt u 2 i * u i ^ 1) * midJ s u J r j t +
        (∑ i, wt u 2 i * u i ^ 2) * topH s J r t := by
    simp only [contracted,atGrid,expand J h,map_add,map_smul,smul_eq_mul,Finset.sum_mul,
      ← Finset.sum_add_distrib,topH,midJ,B]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,weight hu 2 0 (by decide),weight hu 2 1 (by decide)]
  simp

lemma star_zero (hu : Function.Injective u) (low : Low J)
    (z : Step2 a s u R k (topH s J) (midJ s u J)) (p q e h : ℕ)
    (hp : p ≤ 2) (pq : p+q ≤ 3) (he : e < a) (hh : h < a) :
    pair (star R k) (table s u J p q e h) = 0 := by
  rw [star_contract]
  interval_cases p
  · have zero : contracted s u J 0 = 0 := by
      funext r j t; simpa [contracted,wt] using mean_zero s hu J r t j
    simp [zero,L]
  · have eq : contracted s u J 1 = fun r _ t => topH s J r t := by
      funext r j t
      have v := extract (d:=2) hu J (u j) (r:=1) (by decide)
      rw [if_pos (by decide)] at v
      simpa [contracted,atGrid,top,topH,Fin.sum_univ_succ,low 2 1 (by decide),
        low 2 2 (by decide)] using congrArg (ev _ (s r) (s t)) v
    rw [eq]; exact z.1 q e h (by omega) he hh
  · let b := ∑ i, wt u 2 i * u i ^ 2
    have v : L s u R k (contracted s u J 2) q e h =
        L s u R k (midJ s u J) q e h + b * L s u R k (fun r _ t => topH s J r t) q e h := by
      simp only [L,contract2 s hu low,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by unfold b; ring
    rw [v,z.1 q e h (by omega) he hh,z.2 q e h (by omega) he hh,mul_zero,add_zero]

lemma pair_zero (hn : n=2*a+1) (hs : Function.Injective s) (hu : Function.Injective u)
    (adj : Adjacency R) (ho : orthogonal R) (low : Low J) (sym : Sym s u J)
    (z : Step2 a s u R k (topH s J) (midJ s u J)) (p q e h : ℕ)
    (hp : p ≤ 2) (hq : q ≤ 1) (he : e < a) (hh : h < a) :
    pair R (table s u J p q e h) = 0 := by
  have f : rev (table s u J p q e h) = table s u J q p h e := by
    funext r i t j
    simp only [rev,table,sym t j r i,mul_comm]
  rw [exchange hn hs hu adj ho k low p q e h (by omega) he hh,
    pair_rev,f,star_zero hu low z _ _ _ _ hp (by omega) he hh,
    star_zero hu low z _ _ _ _ (by omega) (by omega) hh he,add_zero]
end
end Harborth.FourColumn
