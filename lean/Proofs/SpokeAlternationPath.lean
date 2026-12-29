import SpokeExtractBox
import SpokeKeysDefs
import EvenStageStart
import EvenStageDual

/-! K567 §4. Cyclic exchange for the single row difference, on the odd grid. -/
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d L m n : ℕ} {J : Box K (d+L) (a+L)}
  (E : EvenStage.Data K (2*a+1) (2*d)) (P : Pairing K (2*a+1) (2*d))

lemma swap_val {A : Box K m n} (sym : Symm A) (u s v y : K) :
    val A v y u s = val A u s v y := by
  unfold val
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
  rw [sym g f h e]
  ring

def rowTestJ (J : Box K m n) (p q k : ℕ) : Func K :=
  fun u s v y => (s+y)*val J u s v y*u^p*v^q*s^k*y^k

lemma row_defect (hp : Path P) (ho : orthogonal E.matrix) (adj : Adjacency E.matrix)
    (cap : Support a d L J) {p q k : ℕ} (pq : p ≤ q+1) (hq : q < d) (hk : k < a) :
    E.defect P (rowTestJ J p q k) = 0 := by
  let M (f g : Fin (d+L)) (e h : Fin (a+L)) : Func K :=
    mono (f.val+p) (e.val+k+1) (g.val+q) (h.val+k) +
    mono (f.val+p) (e.val+k) (g.val+q) (h.val+k+1)
  have eq : rowTestJ J p q k = ∑ f, ∑ g, ∑ e, ∑ h, J f g e h • M f g e h := by
    funext u s v y
    simp only [rowTestJ,val,mul_sum,sum_mul,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      M,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [map_sum]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ => sum_eq_zero fun h _ => ?_
  by_cases z : J f g e h = 0
  · simp [z]
  have c := (cap f g e h z).1
  unfold caps at c
  unfold M
  rw [map_smul,map_add,E.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    E.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),add_zero,smul_zero]

variable [CharP K 2]

lemma row_pair (hp : Path P) (ho : orthogonal E.matrix) (adj : Adjacency E.matrix)
    (sym : Symm J) (cap : Support a d L J)
    (tests : Keys.Tests (E.along P) L (fun u s v y => (u+v)*(s+y)*val J u s v y))
    {p q k : ℕ} (pq : p = q ∨ p = q+1) (hq : q < d) (hk : k < a) :
    E.quad E.matrix (rowTestJ J p q k) = 0 := by
  have eq := row_defect E P hp ho adj cap (p:=p) (by omega) hq hk
  simp only [EvenStage.Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    sub_eq_zero] at eq
  rw [eq,← map_add]
  rcases pq with rfl|rfl
  · have z : rowTestJ J p p k + EvenStage.flip (rowTestJ J p p k) = 0 := by
      funext u s v y
      change rowTestJ J p p k u s v y + rowTestJ J p p k v y u s = 0
      unfold rowTestJ
      rw [swap_val sym u s v y,← char2_sub_eq_add]
      ring
    rw [z,map_zero]
  · refine Eq.trans ?_ (tests 0 (by omega) q q k k (by omega) (by omega) (by omega) (by omega))
    simp only [EvenStage.Data.quad,LinearMap.coe_mk,AddHom.coe_mk,rowTestJ,Pi.add_apply,
      EvenStage.flip,Keys.test,EvenStage.Data.along,EvenStage.Data.replaceLift,mon]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    rw [swap_val sym (E.u i) (E.x s) (E.u j) (E.x t),pow_succ,pow_succ]
    ring

def CrossJ (J : Box K (d+L) (a+L)) :=
  ∀ p i q j, p ≠ q → i ≠ j → E.bit p i q j = true →
    val J (E.u i) (E.x p) (E.u j) (E.x q) = 0

omit [CharP K 2] in
lemma trans_adj (adj : Adjacency E.matrix) : Adjacency E.transpose.matrix := by
  intro b i j y
  exact (adj i b y j).trans (add_comm _ _)

lemma row_matrix (adj : Adjacency E.matrix) (cross : CrossJ E J) (p q k : ℕ) :
    E.quad E.matrix (rowTestJ J p q k) =
    Z (E.transpose.tournaments (trans_adj E adj)) E.u E.x
      (fun i s y => val J (E.u i) s (E.u i) y) k k (p+q) := by
  simp only [EvenStage.Data.quad,LinearMap.coe_mk,AddHom.coe_mk,rowTestJ,Z,response,
    sum_mul,mul_sum,lagWt_eq_lagrangeWeight]
  rw [Tri.interchange]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [char2_sub_eq_add]
    by_cases e : s = t
    · simp [e,char2_add_self]
    by_cases h : E.bit s i t i = true
    · have ht : E.transpose.bit i s i t = true := h
      simp only [EvenStage.Data.tournaments,EvenStage.Data.matrix,if_neg e,if_pos h,if_pos ht,pow_add,
        tourEntry_one]; ring
    · have ht : ¬ E.transpose.bit i s i t = true := h
      simp only [EvenStage.Data.tournaments,EvenStage.Data.matrix,if_neg e,if_neg h,if_neg ht,
        tourEntry_zero]; ring
  · intro j _ ne
    refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
    by_cases eq : s = t
    · simp [eq,char2_add_self]
    by_cases b : E.bit s i t j
    · simp [cross s i t j eq ne.symm b]
    simp [EvenStage.Data.matrix,b]

theorem response_zero (hp : Path P) (ho : orthogonal E.matrix) (adj : Adjacency E.matrix)
    (sym : Symm J) (cap : Support a d L J) (cross : CrossJ E J)
    (tests : Keys.Tests (E.along P) L (fun u s v y => (u+v)*(s+y)*val J u s v y))
    (i : Fin (2*d)) (k : ℕ) (hk : k < a) :
    response (E.transpose.tournaments (trans_adj E adj) i) E.x
      (fun s y => val J (E.u i) s (E.u i) y) k k = 0 := by
  refine separate_rows _ _ E.hu _ (fun i s y => val J (E.u i) s (E.u i) y) k k ?_ i
  intro r hr t ht
  let q := (r+t)/2
  let p := r+t-q
  have h := row_pair E P hp ho adj sym cap tests (q:=q) (p:=p)
    (by unfold p q; omega) (by unfold q; omega) hk
  rw [row_matrix E adj cross,show p+q=r+t by unfold p q;omega] at h
  exact h
end
end Harborth.BasePaper.Spoke.Extract

