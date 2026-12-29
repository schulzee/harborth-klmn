import ParallelSmallOddSeries
import SpokeStrictMixed
import SpokeStrictLeading
import SpokeCoupledTarget

namespace Harborth.BasePaper.Spoke.Coupled
open Harborth.ParallelSmallOdd Finset Polynomial Pencil
noncomputable section
variable {K : Type} [Field K] {a d h m n b : ℕ}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}

def bundle (F : PolyMat K a d h) (N : ℕ) (p q : Index a d h) (Y : ℕ → K) (x : K) :=
  ∑ t ∈ range (N+1), if t + (p.k-h) + (h-q.k) ≤ N then
    (F p q).coeff t * x ^ (p.k + (N-(t+(p.k-h)+(h-q.k)))) *
      Y (N-(t+(p.k-h)+(h-q.k))) else 0

theorem top_pair (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (p q : Index a d h) (Y : ℕ → K) (bn : b ≤ n) :
    (∑ i, wt z (h+b) i * bundle F (n-b) p q Y (z i)) =
      if p.k+b ≤ h then U F n p q * Y (h-b-p.k) else 0 := by
  unfold bundle
  simp only [mul_sum]
  rw [sum_comm]
  let t₀ := n - ((h-p.k)+(h-q.k))
  rw [sum_eq_single t₀]
  · by_cases ne : (F p q).coeff t₀ = 0
    · simp [ne,U,← show t₀ = n - ((h-p.k)+(h-q.k)) from rfl]
    have lo := ord.grid p q t₀ ne
    have hi := ord.mixed ne
    dsimp [t₀] at lo hi
    by_cases lt : t₀ + (p.k-h) + (h-q.k) ≤ n-b
    · have a : p.k+b ≤ h := by unfold t₀ at lt; omega
      by_cases r : (h-p.k)+(h-q.k) ≤ n
      swap
      · have e := weight_power hz (h+b) (p.k+(n-b-(t₀+(p.k-h)+(h-q.k)))) (by dsimp [t₀] at lt ⊢; omega)
        rw [if_neg (by dsimp [t₀] at lt ⊢; omega)] at e
        simp only [if_pos lt,if_pos a,U,if_neg r,zero_mul]
        let v := n-b-(t₀+(p.k-h)+(h-q.k))
        calc
          _ = (F p q).coeff t₀ * (∑ i, wt z (h+b) i * z i^(p.k+v)) * Y v := by
              rw [mul_sum,sum_mul]
              exact sum_congr rfl fun _ _ => by unfold v; ring
          _ = 0 := by unfold v; rw [e,mul_zero,zero_mul]
      have k : n-b-(t₀+(p.k-h)+(h-q.k)) = h-b-p.k := by unfold t₀; omega
      simp only [if_pos lt,if_pos a,k,U,if_pos r]
      have e := weight_power hz (h+b) (p.k+(h-b-p.k)) (by omega)
      rw [if_pos (by omega)] at e
      calc
        _ = (F p q).coeff t₀ * (∑ i, wt z (h+b) i * z i^(p.k+(h-b-p.k))) *
              Y (h-b-p.k) := by
            rw [mul_sum,sum_mul]
            exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [e,mul_one]
    · simp only [if_neg lt,mul_zero,sum_const_zero]
      unfold t₀ at lt
      split_ifs <;> simp_all only [U] <;> split_ifs <;> first | omega | simp
  · intro t _ nt
    by_cases ne : (F p q).coeff t = 0
    · simp [ne]
    by_cases lt : t+(p.k-h)+(h-q.k) ≤ n-b
    swap
    · simp [lt]
    have hi := ord.mixed ne
    unfold t₀ at nt
    have e := weight_power hz (h+b) (p.k+(n-b-(t+(p.k-h)+(h-q.k)))) (by omega)
    rw [if_neg (by omega)] at e
    simp only [if_pos lt]
    let r := n-b-(t+(p.k-h)+(h-q.k))
    calc
      _ = (F p q).coeff t * (∑ i, wt z (h+b) i * z i^(p.k+r)) * Y r := by
          rw [mul_sum,sum_mul]
          exact sum_congr rfl fun _ _ => by unfold r; ring
      _ = 0 := by unfold r; rw [e,mul_zero,zero_mul]
  · intro nt
    rw [mem_range] at nt
    have lt : ¬ t₀ + (p.k-h) + (h-q.k) ≤ n-b := by omega
    simp [lt]

theorem top (ord : Orders F m n) (strict : n < m) (hz : Function.Injective z)
    (Y : Index a d h → Index a d h → ℕ → K)
    (eq : ∀ i, (∑ p, ∑ q, bundle F (n-b) p q (Y p q) (z i)) = 0) :
    (∑ p, ∑ q, if p.k+b ≤ h then U F n p q * Y p q (h-b-p.k) else 0) = 0 := by
  by_cases bn : b ≤ n
  · have v := congrArg (fun f : Fin (2*h+1) → K => ∑ i, wt z (h+b) i * f i)
      (funext eq)
    simp only [mul_sum,mul_zero,sum_const_zero] at v
    rw [sum_comm] at v
    refine Eq.trans ?_ v
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := univ) (t := univ) (f := fun i q =>
      wt z (h+b) i * bundle F (n-b) p q (Y p q) (z i))]
    exact sum_congr rfl fun q _ => (top_pair ord strict hz p q (Y p q) bn).symm
  · refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    unfold U
    split_ifs <;> first | omega | simp

#print axioms top
end
end Harborth.BasePaper.Spoke.Coupled
