import K24Leg
import TripStars
namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Harborth.Upper Cut Finset
open scoped Classical
noncomputable section
variable {c : ℕ} (D : Drawing 2 4 (2*c))

def fee (i : Fin 4) (j : Fin (2*c)) (z : Fin 4 ⊕ Fin (2*c)) :=
  score D (leg 0 z) (B j i) + score D (leg 1 z) (B j i)

lemma leg_deficit : deficitA (a:=1) (b:=2) (c:=c) D =
    4*(c:ℝ)*c - ((∑ i, ∑ j, ∑ z, fee D i j z : ℕ) : ℝ) := by
  have pair (i j z) : fee D i j z = ∑ p, score D (B j i) (leg p z) := by
    rw [Fin.sum_univ_two,fee,score_symm D (leg _ _),score_symm D (leg _ _)]
  have one (j) : (∑ i, ∑ z, fee D i j z) =
      touchB D j + ∑ v, cross D (A v) (B j) := by
    simp_rw [pair,Fintype.sum_sum_type,sum_add_distrib]
    congr 1
    · unfold touchB cross
      rw [sum_comm (f:=fun p i => ∑ k, score D (B j i) (core p k))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      rfl
    · rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [cross_symm]
      rfl
  rw [sum_comm]
  simp_rw [one,sum_add_distrib]
  unfold deficitA mixedC
  rw [sum_comm (f:=fun u v => (cross D (A u) (B v):ℝ))]
  push_cast
  ring

open Dart in
lemma stars_pointwise {l m n : ℕ} (P : Drawing l m n) :
    ∃ S : Stars l m n, ∀ e d, S.wt e d ≤ score P e d := by
  obtain ⟨N,⟨M⟩⟩ := Dart.build P
  refine ⟨Dart.make M,fun e d => ?_⟩
  unfold score
  have path (e : Edge l m n) : (make M).pathOf e = whole M (forward e) := by
    change pieces M (ends e).1 (ends e).2 = _
    rw [pieces,dif_pos (edge_color e)]
    rfl
  by_cases s : Separate e d
  · by_cases hit : hits P e d
    · rw [Stars.wt,if_pos s,if_pos hit]
      omega
    · have dis : Disjoint (Set.range (P.arc (edge (forward e))))
          (Set.range (P.arc (edge (forward d)))) := by
        rw [edge_forward,edge_forward]
        by_contra bad
        exact hit ⟨s,bad⟩
      rw [Stars.wt,if_pos s,path,path,far_whole M dis]
      simp
  · rw [Stars.wt,if_neg s]
    exact Nat.zero_le _

end
end Harborth.TripArc.Peel

