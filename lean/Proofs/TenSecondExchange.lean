import TenSecondDefs
import SpokeAlternationFixed
import EvenStageStart
namespace Harborth.EvenStage.Ten.Second
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K} {P : Pairing K 9 10}
set_option maxHeartbeats 1200000
def item (p k l : ℕ) (W : Func K) : Func K :=
  fun u s v y => (u+v) * W u s v y * u^p * v^p * s^k * y^l

private lemma exchange (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (cap : NextCap B) {p k l : ℕ} (hpd : p < 5) (hk : k ≤ 4) (hl : l ≤ 4) :
    D.defect P (item p k l (eval B)) = 0 := by
  let W := fun (i j : Fin 7) (b c : Fin 6) =>
    mono (p+i.val+1) (k+b.val) (p+j.val) (l+c.val) +
    mono (K:=K) (p+i.val) (k+b.val) (p+j.val+1) (l+c.val)
  have eq : item p k l (eval B) = ∑ i, ∑ j, ∑ b, ∑ c, B i j b c • W i j b c := by
    funext u s v y
    simp only [item,eval,OrderOne.Shift.val,mono,Finset.sum_apply,Pi.smul_apply,
      W,Pi.add_apply,smul_eq_mul,mul_sum,sum_mul,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [map_sum,map_smul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun b _ =>
    sum_eq_zero fun c _ => ?_
  by_cases z : B i j b c = 0
  · rw [z,zero_smul]
  have h := cap i j b c z
  unfold W
  rw [map_add,D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),add_zero,smul_zero]

lemma diagonal_test [CharP K 2]
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (hl : D.lift = lift D.matrix P)
    (div : Divided J B)
    (sy : ∀ i j k l, B i j k l = B j i l k) (cap : NextCap B)
    (test : FirstTests D J)
    {p k l : ℕ} (hcase : k=l ∨ k=l+1) (hq : p < 5) (hk : k ≤ 4) :
    D.quad D.matrix (item p k l (eval B)) = 0 := by
  have ex := exchange ho adj hp cap (l:=l) hq hk (by omega)
  have eq : EvenStage.flip (item p k l (eval B)) = item p l k (eval B) := by
    funext u s v y
    change item p k l (eval B) v y u s = _
    have es : eval B v y u s = eval B u s v y := by
      unfold eval OrderOne.Shift.val
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      rw [sy j i c b]; ring
    rw [item,es]; unfold item; ring
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,eq,
    ← hl,sub_eq_zero] at ex
  rw [ex]
  rcases hcase with rfl|rfl
  · exact CharTwo.add_self_eq_zero _
  have h := test p p l l (by omega) (by omega) (by omega)
  unfold E at h
  rw [← map_add,← h]
  congr 1
  funext u s v y
  simp only [Pi.add_apply,item,pow_succ]
  rw [div u s v y]
  ring

variable [CharP K 2]

lemma cross_next (f : Fits D J) (d : Divided J B) :
    ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
      eval B (D.u i) (D.x p) (D.u j) (D.x q) = 0 := by
  intro p i q j h g b
  have e := f.cross p i q j h g b
  rw [d _ _ _ _] at e
  exact (mul_eq_zero.mp e).resolve_left (by
    rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr (D.hx.ne h))

lemma common (adj : Adjacency D.matrix) (f : Fits D J) (div : Divided J B)
    (p k l : ℕ) : D.quad D.matrix (item p k l (eval B)) =
      Z (D.tournaments adj) D.x D.u (fun a u v => eval B u (D.x a) v (D.x a)) p p (k+l) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,item,Z,response,
    lagWt_eq_lagrangeWeight,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h,CharTwo.add_self_eq_zero]
    simp only [Data.tournaments,if_neg h,Data.matrix,CharTwo.sub_eq_add,pow_add]
    split <;> simp
    ring
  intro b _ ne
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · simp [h,CharTwo.add_self_eq_zero]
  by_cases e : D.bit a i b j = true
  · simp [cross_next f div a i b j ne.symm h e]
  simp [Data.matrix,e]

lemma response_eq_zero (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (hl : D.lift = lift D.matrix P) (f : Fits D J) (div : Divided J B)
    (sy : ∀ i j k l, B i j k l = B j i l k) (cap : NextCap B)
    (test : FirstTests D J) (a : Row) (p : ℕ) (h : p < 5) :
    response (D.tournaments adj a) D.u (fun u v => eval B u (D.x a) v (D.x a)) p p = 0 := by
  let W := fun b u v => eval B u (D.x b) v (D.x b)
  have e : (fun b => lagWt D.x b ^ 2 * response (D.tournaments adj b) D.u (W b) p p) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hx
    intro i
    change Z (D.tournaments adj) D.x D.u W p p i.val = 0
    have g := diagonal_test ho adj hp hl div sy cap test (k:=(i.val+1)/2) (l:=i.val/2)
      (by omega) h (by omega)
    rw [common adj f div,show (i.val+1)/2 + i.val/2 = i.val by omega] at g
    exact g
  have nz : lagWt D.x a ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero D.hx a
  exact (mul_eq_zero.mp (congrFun e a)).resolve_left (pow_ne_zero _ nz)

#print axioms response_eq_zero
end
end Harborth.EvenStage.Ten.Second
