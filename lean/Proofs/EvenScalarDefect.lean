import EvenScalarExchange
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {L : EvenScalar.Coeff K}

def probe (a d : ℕ) (L : EvenScalar.Coeff K) (p k l : ℕ) : Func K :=
  fun u x v y => (u+v) * poly a d L u x v y * (u^p*x^k*v^p*y^l)

theorem poly_sym (a d : ℕ) (sym : ∀ f e g h, L f e g h = L g h f e) (u x v y : K) :
    poly a d L v y u x = poly a d L u x v y := by
  rw [expand_poly,expand_poly,← Equiv.sum_comp (Equiv.prodComm _ _)
    (fun m : OrderTwo.Pair a d => entry L m * OrderTwo.basis m v y u x)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.prodComm_apply,entry,Prod.swap,OrderTwo.basis,mono]
  rw [sym]; ring

theorem probe_flip (a d : ℕ) (sym : ∀ f e g h, L f e g h = L g h f e) (p k l : ℕ) :
    EvenStage.flip (probe a d L p k l) = probe a d L p l k := by
  funext u x v y
  change probe a d L p k l v y u x = _
  unfold probe
  rw [poly_sym a d sym u x v y]; ring

variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
variable {p k l : ℕ}
theorem probe_defect [CharP K 2] (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (s : StageCaps a d (i+1) L) (hp : p < d) (hk : k ≤ a) (hl : l < a) :
    D.defect (root r t) (probe a d L p k l) = 0 := by
  let W (m : OrderTwo.Pair a d) : Func K :=
    fun u x v y => (u+v)*OrderTwo.basis m u x v y * (u^p*x^k*v^p*y^l)
  have e : probe a d L p k l = ∑ m, entry L m • W m := by
    funext u x v y
    simp only [probe,expand_poly,W,Finset.mul_sum,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e,map_sum]
  apply Finset.sum_eq_zero
  intro m _
  by_cases z : entry L m = 0
  · simp [z]
  have cap := s _ _ _ _ z
  have eq : W m = mono (m.1.1.val+p+1) (m.1.2.val+k) (m.2.1.val+p) (m.2.2.val+l) +
      mono (m.1.1.val+p) (m.1.2.val+k) (m.2.1.val+p+1) (m.2.2.val+l) := by
    funext u x v y
    simp only [W,OrderTwo.basis,mono,Pi.add_apply,pow_add,pow_one]; ring
  rw [map_smul,eq,map_add,D.defect_mono ho adj (path_root r t) (by omega) (by omega)
    (by omega) (by omega),D.defect_mono ho adj (path_root r t) (by omega) (by omega)
    (by omega) (by omega),add_zero,smul_zero]

theorem probe_path (L : EvenScalar.Coeff K) (p k l : ℕ) :
    D.quad (lift D.matrix (root r t)) (probe a d L p k l) =
      OrderOne.Ftest D r t (poly a d L) (p+1) p k l +
      OrderOne.Ftest D r t (poly a d L) p (p+1) k l := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,probe,OrderOne.Ftest,OrderOne.tests,
    rawF,powerWeight,OrderOne.lifted,OrderOne.Pmask,OrderOne.Vmask,lift_root,
    lagWt_eq_lagrangeWeight,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring

variable [CharP K 2]
theorem probe_rows (adj : Adjacency D.matrix) (ha : 3 ≤ a) (hd : 3 ≤ d) (s : StageCaps a d i L)
    (cross : OrderOne.Crossed D (poly a d L)) (p k l : ℕ) :
    D.quad D.matrix (probe a d L p k l) =
      EvenStage.Z (D.tournaments adj) D.x D.u
        (fun b => EvenStage.Tri.value (commonTable a d L (D.x b))) p p (k+l) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,probe,EvenStage.Z,response,
    lagWt_eq_lagrangeWeight,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro h _
    by_cases eq : j = h
    · simp [eq,CharTwo.add_self_eq_zero]
    have ht : tourEntry (K:=K) ((D.tournaments adj b).adj j h) = D.matrix b j b h := by
      simp only [Data.tournaments,if_neg eq,Data.matrix]; split <;> simp
    have he : poly a d L (D.u j) (D.x b) (D.u h) (D.x b) =
        EvenStage.Tri.value (commonTable a d L (D.x b)) (D.u j) (D.u h) :=
      (grid D ha hd).row_poly s hd b _ _
    rw [ht,he,CharTwo.sub_eq_add]; ring
  intro c _ ne
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro h _
  by_cases eq : j = h
  · simp [eq,CharTwo.add_self_eq_zero]
  by_cases e : D.bit b j c h = true
  · simp [cross b j c h ne.symm eq e]
  simp [Data.matrix,e]

#print axioms probe_rows
end
end Harborth.EvenScalar.Grid
