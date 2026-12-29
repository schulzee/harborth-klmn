import SevenRowShift
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d i : ℕ}
set_option maxHeartbeats 2200000
variable (D : Data K 7 (2*d)) (r : Fin 7) (t : Fin (2*d))
variable {J : Coeff K 3 d 2} {W : Raw K d}

lemma raw_exchange (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (cap : CapsAtRaw (i+1) W) {p k l : ℕ}
    (hp : p < d) (hk : k ≤ 3) (hl : l ≤ 3) :
    D.defect (root r t) (mult p p k l (rawEval W)) = 0 := by
  have ex : mult p p k l (rawEval W) = ∑ a, ∑ b, W a b •
      mult p p k l (fun u s v y => term a u s * term b v y) := by
    funext u s v y
    simp only [mult,rawEval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ex,map_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine sum_eq_zero fun b _ => ?_
  by_cases z : W a b = 0
  · simp [z]
  have h := cap a b z
  unfold capSlot at h
  rw [map_smul,mult_term,map_add,
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    zero_add,smul_zero]

lemma raw_flip (sy : ∀ a b, W a b = W b a) (p k l : ℕ) :
    EvenStage.flip (mult p p k l (rawEval W)) = mult p p l k (rawEval W) := by
  funext u s v y
  have e : rawEval W v y u s = rawEval W u s v y := by
    rw [rawEval,rawEval,sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sy b a]; ring
  change mult p p k l (rawEval W) v y u s = _
  rw [mult,e,mult]
  ring

variable [CharP K 2]

def Square (D : Data K 7 (2*d)) (J : Func K) :=
  ∀ p k l : ℕ, p < d → k ≤ 3 → l ≤ 3 → E D J p p k l = 0

lemma diag_next (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (cap : CapsAtRaw (i+1) W) (sy : ∀ a b, W a b = W b a)
    (div : ∀ u s v y, eval J u s v y = (s+y)*rawEval W u s v y)
    (sq : Square (D.along (root r t)) (eval J)) (p k l : ℕ)
    (hp : p < d) (hk : k ≤ 3) (hl : l ≤ 3) (eq : k=l ∨ k=l+1) :
    D.quad D.matrix (mult p p k l (rawEval W)) = 0 := by
  have e := raw_exchange D r t ho adj cap hp hk hl
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    raw_flip sy,sub_eq_zero] at e
  rw [e]
  change E (D.along (root r t)) (rawEval W) p p k l +
    E (D.along (root r t)) (rawEval W) p p l k = 0
  rcases eq with rfl | rfl
  · exact CharTwo.add_self_eq_zero _
  rw [← shift_E _ _ _ div,sq _ _ _ hp hl hl]
lemma square_of_trace {adj : Adjacency D.matrix}
    (row : D.RowTrace (a:=3) adj (eval J))
    (sm : Small D (eval J))
    (zero : ∀ i u v, eval J u (D.x i) v (D.x i) = 0) : Square D (eval J) := by
  intro p k l hp hk hl
  by_cases le : p+2 ≤ d
  · exact sm _ _ _ _ le le hk hl
  have e := row (fun _ _ _ => 0) (by intros; rw [zero,mul_zero])
    (p+1) p k l (by omega) hp hk hl
  simp only [Z,response,mul_zero,zero_mul,sum_const_zero] at e
  refine Eq.trans ?_ e.symm
  unfold E
  congr 1
  funext u s v y
  ring

lemma next_half {C : Coeff K 3 d 2}
    (cap : CapsAt i J) (next : CapsAt (i+1) C)
    (div : ∀ u s v y, eval J u s v y = (s+y) * eval C u s v y)
    (sm : Small (D.along (root r t)) (eval J))
    (sq : Square (D.along (root r t)) (eval J))
    (z : Atom 3 d 2) (ne : C z ≠ 0) :
    (D.along (root r t)).key C z.val.1.1 z.val.2.1 z.val.1.2 z.val.2.2 = 0 := by
  rw [key_div _ _ _ div]
  have h := next z ne
  unfold capSlot at h
  have o := z.property.1
  by_cases e : z.val.1.1.val = z.val.2.1.val
  · rw [e]
    exact sq _ _ _ (by omega) (by omega) (by omega)
  by_cases e' : z.val.2.1.val+2 ≤ d
  · exact sm _ _ _ _ (by omega) e' (by omega) (by omega)
  exact cyclic_E D r t cap _ _ (by omega) (by omega)
end
end Harborth.BasePaper.Spoke.Seven
