import SpokeStrictMoment
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Pencil Coupled
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K] [CharP K 2]
variable (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

def traceForm (rev : Bool) (i : Fin (2*h+1)) (α β : ℕ) (p q : Index a d h) :=
  ∑ u, ∑ v : Cell a d, G.spoke α p.j u * G.grid d β q.j v.1 v.2 * turn D rev i u v

variable (ht : ∀ j, G.t j ≠ 0) (ord : Orders F m n) (small : m ≤ n)
include ht ord small
theorem on_trace (rev : Bool) (ax ay β e : ℕ) (hx : ax < d) (hy : ay ≤ a)
    (he : 0 < e) (em : e ≤ m) (p q : Index a d h) (hq : q.k = h+e) (i : Fin (2*h+1)) :
    raw G z D F rev i (m-e) ax ay β e p q (m-e) =
      M F m p q * z i ^ p.k * traceForm G D rev i (ax+ay) β p q := by
  by_cases x : p.k ≤ h
  · have a : m - (p.k-h+(q.k-h)) = m-e := by omega
    simp only [raw,if_pos (show m-e + (p.k-h) + (h-q.k) ≤ m-e by omega),
      show m-e-(m-e+(p.k-h)+(h-q.k)) = 0 by omega,Nat.add_zero,M,
      if_pos (show p.k-h+(q.k-h) ≤ m by omega),a,crossForm,traceForm,
      moving_zero G _ ax ay p.j hx hy p.hj,shifted_eq G q β e hq.symm ht]
  have a : M F m p q = 0 := by by_contra ne; have := ord.spoke_cap small ne; omega
  simp only [a,zero_mul,raw,if_neg (show ¬m-e+(p.k-h)+(h-q.k) ≤ m-e by omega)]

variable (hd : 0 < d) (hz : Function.Injective z) (van : Vanish G z D F)
include hd hz van

theorem trace_moment (rev : Bool) (α β e r : ℕ)
    (ha : α < a+d) (hb : β < a+d) (he : 0 < e) (hr : r < h+e) :
    ∑ i, wt z r i * (∑ p, ∑ q, if q.k = h+e then
      M F m p q * z i ^ p.k * traceForm G D rev i α β p q else 0) = 0 := by
  by_cases em : e ≤ m
  case neg =>
    refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_)
    split
    · have x : M F m p q = 0 := if_neg (by omega)
      rw [x,zero_mul,zero_mul]
    rfl
  let ax := min α (d-1)
  let ay := α - ax
  have hx : ax < d := by unfold ax; omega
  have hy : ay ≤ a := by unfold ay ax; omega
  have hxy : ax+ay = α := by unfold ay ax; omega
  let T (i : Fin (2*h+1)) (p q : Index a d h) (t : ℕ) :=
    wt z r i * raw G z D F rev i (m-e) ax ay β e p q t
  have eq : ∑ i, ∑ p, ∑ q, ∑ t ∈ range (m-e+1), T i p q t = 0 := by
    simp only [T,← mul_sum,raw_zero G z D F van,mul_zero,sum_const_zero]
  simp only [mul_sum]
  rw [sum_comm] at eq ⊢
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm,sum_comm (f:=fun i q => ∑ t ∈ range (m-e+1), T i p q t)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (f:=fun i t => T i p q t)]
  have bad (t : ℕ) (hn : ¬ (q.k = h+e ∧ t = m-e)) : ∑ i, T i p q t = 0 :=
    discard G z D F hd ht hz ord small rev ax ay β e r hx hy hb he em hr p q t hn
  by_cases hq : q.k = h+e
  · rw [sum_eq_single_of_mem (m-e) (mem_range.mpr (by omega))
      (fun t _ hne => bad t (fun h => hne h.2))]
    simp only [if_pos hq,T,on_trace G z D F ht ord small rev ax ay β e hx hy he em p q hq,hxy]
  rw [sum_eq_zero (f:=fun t => ∑ i, T i p q t) (fun t _ => bad t (fun h => hq h.1))]
  simp [hq]
#print axioms trace_moment
end
end Harborth.BasePaper.Spoke
