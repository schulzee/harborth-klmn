import EvenStagePad

/-! Card 202, Lemma 5(e). Cyclic exchange for the next quotient
against a diagonal column multiplier. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri
noncomputable section
variable {K : Type} [Field K] {a d N p k l : ℕ} {Q : Table K d d}

def diagTest (J : Func K) (p k l : ℕ) : Func K :=
  fun u s v y => (u+v)*J u s v y*u^p*v^p*s^k*y^l

lemma flip_test (cap : Caps a N Q) (sym : CoeffSym Q) (p k l : ℕ) :
    flip (diagTest (W Q) p k l) = diagTest (W Q) p l k := by
  funext u s v y
  have sw : W Q v y u s = W Q u s v y := by
    rw [cap.expansion,cap.expansion]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun m => ?_
    simp only [arr,basis,Equiv.prodComm_apply,Prod.swap,mono]
    rw [sym m.1.1 m.1.2 m.2.1 m.2.2]
    ring
  simp only [flip,LinearMap.coe_mk,AddHom.coe_mk,diagTest,sw]
  ring

variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))

lemma diag_defect (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (cap : Caps a (N+1) Q) (hp : p < d) (hk : k ≤ a) (hl : l < a) :
    D.defect (root r t) (diagTest (W Q) p k l) = 0 := by
  let M (m : Pair a d) : Func K :=
    mono (m.1.1.val+p+1) (m.1.2.val+k) (m.2.1.val+p) (m.2.2.val+l) +
    mono (m.1.1.val+p) (m.1.2.val+k) (m.2.1.val+p+1) (m.2.2.val+l)
  have eq : diagTest (W Q) p k l = ∑ m, arr a Q m • M m := by
    funext u s v y
    simp only [diagTest,cap.expansion,Finset.mul_sum,Finset.sum_mul,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,M,basis,mono,pow_add,pow_one]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases h : arr a Q m = 0
  · simp [h]
  have c := cap m.1.1 m.1.2 m.2.1 m.2.2 h
  unfold M
  rw [map_smul,map_add,
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),add_zero,smul_zero]

lemma diag_path (J : Func K) (p k l : ℕ) :
    D.quad (lift D.matrix (root r t)) (diagTest J p k l) = E (Ftest D r t J) p p k l := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,diagTest,lift_root,E,Ftest,tests,
    rawF,powerWeight,lifted,Pmask,Vmask,lagWt_eq_lagrangeWeight,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma diag_matrix [CharP K 2] (adj : Adjacency D.matrix) (hd : 2 ≤ d)
    (hc : Crossed D (W Q)) (p k l : ℕ) :
    D.quad D.matrix (diagTest (W Q) p k l) =
      Z (D.tournaments adj) D.x D.u (fun b => value (direct Q (D.x b))) p p (k+l) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,diagTest,Z,response,
    direct_value hd,Finset.sum_mul,Finset.mul_sum,lagWt_eq_lagrangeWeight]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [char2_sub_eq_add]
    by_cases h : i = j
    · simp [h,char2_add_self]
    simp only [Data.tournaments,Data.matrix,if_neg h,pow_add]
    split <;> simp only [tourEntry_zero,tourEntry_one] <;> ring
  · intro c _ ne
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i = j
    · simp [h,char2_add_self]
    by_cases e : D.bit b i c j
    · simp [hc b i c j ne.symm h e]
    simp [Data.matrix,e]

#print axioms diag_matrix
#print axioms diag_defect
end
end Harborth.EvenStage.OrderOne

