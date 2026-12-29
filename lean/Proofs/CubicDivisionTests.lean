import ConvexDetector
import SpokeExtractDivide
import FamilyCubic

/-! The row trace is symmetric. A coefficient off the diagonal of the
row variables need not be symmetric. Include symmetry and support
equations explicitly in the linear tests over the column field. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}
set_option maxHeartbeats 1800000

abbrev Coord := Fin 7 × Fin 7
abbrev Check := Coord ⊕ Coord ⊕ Coord

def check (T : Tournament (Fin 8)) (w : Fin 8 → K) : Check → Coord → K
  | .inl p, j => if p.1.val+p.2.val ≤ 6 then
      response T w (fun u v => u^j.1.val * v^j.2.val) p.1.val p.2.val else 0
  | .inr (.inl p), j => (if p=j then 1 else 0) - (if p.swap=j then 1 else 0)
  | .inr (.inr p), j => if p.1.val+p.2.val > 6 ∧ p=j then 1 else 0

lemma check_response (T : Tournament (Fin 8)) (w : Fin 8 → K)
    (v : Coord → K) (p q : Fin 7) (hpq : p.val+q.val ≤ 6) :
    (∑ j, check T w (.inl (p,q)) j * v j) =
      response T w (Extract.at2 (fun i j => v (i,j))) p.val q.val := by
  simp only [check,if_pos hpq,response,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Extract.at2,mul_sum,sum_mul,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def extend7 (v : Coord → K) : Tri K 8 :=
  fun i j => if h : i.val < 7 ∧ j.val < 7 then v (⟨i.val,h.1⟩,⟨j.val,h.2⟩) else 0

lemma extend7_value (v : Coord → K) :
    Tri.value (extend7 v) = Extract.at2 (fun i j => v (i,j)) := by
  funext x y
  unfold Tri.value
  rw [Fin.sum_univ_castSucc]
  simp only [extend7,Fin.val_last,lt_self_iff_false,false_and,↓reduceDIte,zero_mul,sum_const_zero,
    add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc]

theorem check_inj [CharP K 2] (T : Tournament (Fin 8)) (w : Fin 8 → K)
    (hw : Function.Injective w) (ind : SixColumn.Independent w) (v : Coord → K)
    (z : ∀ t, ∑ j, check T w t j * v j = 0) : ∀ j, v j = 0 := by
  have sy (j : Coord) : v j = v j.swap := by
    apply sub_eq_zero.mp
    simpa [check,sub_mul,sum_sub_distrib,ite_mul] using z (.inr (.inl j))
  have bound (j : Coord) (h : j.1.val+j.2.val > 6) : v j = 0 := by
    simpa [check,h,ite_mul] using z (.inr (.inr j))
  have sym : Tri.Sym (extend7 v) := by
    intro i j
    unfold extend7
    split_ifs with h h' <;> first | exact sy _ | rfl | omega
  have cap : Tri.Bound (extend7 v) := by
    intro i j ne
    unfold extend7 at ne
    split at ne
    next h =>
      by_contra lt
      exact ne (bound _ (by simp; omega))
    contradiction
  have wd : Tri.Width 7 (extend7 v) := by
    intro i j ne
    unfold extend7 at ne
    split at ne
    · assumption
    contradiction
  have det := Convex.triangular (d:=4) T (by decide) hw ind sym cap wd (by
    intro p q hp hq h
    rw [extend7_value]
    exact (check_response T w v ⟨p,hp⟩ ⟨q,hq⟩ (by simp; omega)).symm.trans (z _))
  rintro ⟨i,j⟩
  simpa [extend7] using congrFun (congrFun det i.castSucc) j.castSucc

lemma check_map (ι : F →+* K) (T : Tournament (Fin 8)) (w : Fin 8 → F) (p j) :
    ι (check T w p j) = check T (ι ∘ w) p j := by
  rcases p with p|p|p
  · simp only [check,response,apply_ite ι,map_sum,map_mul,map_pow,map_sub,map_zero,
      lagWt_eq_lagrangeWeight,lagrangeWeight,map_inv₀,map_prod,Function.comp_apply,
      tourEntry,map_one]
  · simp only [check,map_sub,apply_ite ι,map_zero,map_one]
  · simp only [check,apply_ite ι,map_zero,map_one]
end
end Harborth.BasePaper.Spoke.Cubic

