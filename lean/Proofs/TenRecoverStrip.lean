import TenDivide
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

def qVal (Q : Fin 3 → Fin 4 → K) (s v : K) :=
  ∑ i, ∑ j, Q i j * s^i.val * v^j.val

namespace Recovery

def V (J : Arr K) (k l : Fin 6) (v : K) :=
  ∑ j : Fin 7, J 5 j k l * v^j.val

def coeff (J : Arr K) (i : Fin 3) (j : Fin 4) :=
  J 5 ⟨j.val,by omega⟩ ⟨i.val,by omega⟩ 1

lemma degree_l (fit : Fits D J) (k l : Fin 6) (v : K) (hl : 2 ≤ l.val) : V J k l v = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have z : J 5 j k l = 0 := by
    by_contra nz
    have b := fit.cap _ _ _ _ nz
    unfold Cap at b
    have five : (5 : OrderOne.Shift.I 6).val = 5 := rfl
    omega
  rw [z,zero_mul]

lemma degree_k (fin : Final J) (k l : Fin 6) (v : K) (hk : 4 ≤ k.val) : V J k l v = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have z : J 5 j k l = 0 := by
    by_contra nz
    have b := (fin _ _ _ _ nz).1 hk
    exact absurd b (by decide)
  rw [z,zero_mul]

lemma expand (fit : Fits D J) (fin : Final J) (s v y : K) :
    colStrip J 5 s v y =
      V J 0 0 v + V J 1 0 v*s + V J 2 0 v*s^2 + V J 3 0 v*s^3 +
      y * (V J 0 1 v + V J 1 1 v*s + V J 2 1 v*s^2) := by
  have z : V J 3 1 v = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have h : J 5 j 3 1 = 0 := by
      by_contra nz
      have b := ((fin _ _ _ _ nz).2.2 rfl).2 rfl
      exact absurd b.1 (by decide)
    rw [h,zero_mul]
  have r (k : Fin 6) : (∑ l : Fin 6, V J k l v * s^k.val * y^l.val) =
      V J k 0 v * s^k.val + V J k 1 v * s^k.val * y := by
    simp [Fin.sum_univ_succ,degree_l fit k 2 v (by decide),degree_l fit k 3 v (by decide),
      degree_l fit k 4 v (by decide),degree_l fit k 5 v (by decide)]
  trans ∑ k : Fin 6, ∑ l : Fin 6, V J k l v * s^k.val * y^l.val
  · unfold colStrip
    rw [sum_eq_single_of_mem 5 (mem_univ _)]
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      simp only [V,sum_mul,show (5 : Fin 7).val = 5 by rfl,if_true]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    intro i _ ni
    have h : i.val ≠ 5 := fun e => ni (Fin.ext e)
    simp [h]
  simp only [r]
  simp [Fin.sum_univ_succ,z,degree_k fin 4 0 v (by decide),degree_k fin 4 1 v (by decide),
    degree_k fin 5 0 v (by decide),degree_k fin 5 1 v (by decide)]
  ring
end Recovery
end
end Harborth.EvenStage.Ten

