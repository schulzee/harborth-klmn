import TripPeelWeighted
import Bridge26Stability
namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Cut Finset
open scoped Classical
noncomputable section
variable {l m n a b c : ℕ} (D : Drawing l m n) (t : ℝ)

theorem weighted_leaf (g : Harborth.Upper.Edge l m n → ℝ) (u : Fin n) :
    (∑ i, leaf l m t i * g (star u i)) =
      (∑ i : Fin l, g (A u i)) + t * ∑ j : Fin m, g (B u j) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=l) (n:=m)),Fintype.sum_sum_type]
  simp [leaf,star,cutC,merge,ca,bc,Cut.flip,A,B,mul_sum]

theorem pair_blocks (ht : 0 < t) (u v : Fin n) :
    pairCost D t u v =
      (cross D (A u) (A v) : ℝ)/t + cross D (A u) (B v) +
      cross D (B u) (A v) + t * cross D (B u) (B v) := by
  let g := fun e => ∑ j, leaf l m t j * (score D e (star v j) : ℝ)
  have eq : pairCost D t u v = (∑ i, leaf l m t i * g (star u i))/t := by
    simp [pairCost,g,mul_sum,mul_assoc]
  rw [eq,weighted_leaf t g u]
  have gg (e : Harborth.Upper.Edge l m n) : g e =
      (∑ i, (score D e (A v i):ℝ)) + t * ∑ j, (score D e (B v j):ℝ) :=
    weighted_leaf t (fun d => (score D e d:ℝ)) v
  simp_rw [gg, sum_add_distrib, ← mul_sum]
  unfold cross
  push_cast
  field_simp
  ring

def pureA := (∑ u, ∑ v, (cross D (A u) (A v):ℝ))/2
def pureB := (∑ u, ∑ v, (cross D (B u) (B v):ℝ))/2
def mixedC := ∑ u, ∑ v, (cross D (A u) (B v):ℝ)

variable (P : Drawing (2*a) (2*b) (2*c))

def excessA := ((Bip.count (ab.draw P):ℝ) - a*(a-1:ℝ)*b*(b-1:ℝ)) +
    (pureA P - a*(a-1:ℝ)*c*(c-1:ℝ)) +
    ((∑ u, (touchA P u:ℝ)) - 2*b*a*(a-1:ℝ)*c)

def excessBC := pureB P - b*(b-1:ℝ)*c*(c-1:ℝ)

def deficitA := (2*(a:ℝ)*b*(b-1:ℝ)*c - ∑ u, (touchB P u:ℝ)) +
    (2*(a:ℝ)*b*c*(c-1:ℝ) - mixedC P)

theorem formula (ht : 0 < t) :
    Q a b c P t = Bridge26.Q (excessA P) (excessBC P) (deficitA P) t := by
  have swap : (∑ u, ∑ v, (cross P (B u) (A v):ℝ)) = mixedC P := by
    rw [sum_comm]; unfold mixedC; simp_rw [cross_symm P (B _) (A _)]
  unfold Q total touch
  simp_rw [pair_blocks P t ht,sum_add_distrib,← sum_div,← mul_sum]
  rw [swap]
  unfold Bridge26.Q Bridge26.baseline Bridge26.target excessA excessBC deficitA pureA pureB mixedC
  field_simp
  ring

theorem weighted_deletion (D : Drawing (2*a) (2*b) (2*(c+1)))
    (u v : Fin (2*(c+1))) (hne : u ≠ v) (h : cross D (star u) (star v) = 0) :
    ∃ e : Fin (2*c) ↪ Fin (2*(c+1)), (∀ i, u ≠ e i ∧ v ≠ e i) ∧
    ∀ t : ℝ, 0 < t →
    Bridge26.Q (excessA (c:=c) (sub D e)) (excessBC (c:=c) (sub D e))
      (deficitA (c:=c) (sub D e)) t ≤
    Bridge26.Q (excessA D) (excessBC D) (deficitA D) t := by
  obtain ⟨e,avoid,ok⟩ := weighted D u v hne h
  refine ⟨e,avoid,fun t ht => ?_⟩
  simpa only [formula t _ ht] using ok t ht

#print axioms weighted_deletion
end
end Harborth.TripArc.Peel
