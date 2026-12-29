import TenDefs
import SevenColumnDefs
import SpokeAlternationFixed

/-! K567 §11. The first column quotient admits a row power five, so
prove the cyclic exchange with sum bounds alone. Diagonal tests at
all ten moments force both sets of fixed coefficients to vanish. -/
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients OrderOne.Shift Finset
open Harborth.BasePaper.Spoke.Extract (traceCol trace_val trace_sym extendTri ext_sym ext_bound
  ext_value ext_apply)
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K} {P : Pairing K 9 10}
set_option maxHeartbeats 1200000

private def Bounded (B : Arr K) := ∀ i j k l, B i j k l ≠ 0 →
    i.val ≤ 5 ∧ j.val ≤ 5 ∧ i.val+j.val ≤ 7 ∧ k.val+l.val ≤ 6 ∧
      i.val+l.val ≤ 5 ∧ k.val+j.val ≤ 5

private lemma trace_eq (B : Arr K) (u s y : K) :
    Tri.value (traceCol B u) s y = eval B u s u y := by
  rw [trace_val]
  simp only [eval,OrderOne.Shift.val,Harborth.BasePaper.Spoke.Extract.val]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma exchange (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (cap : Bounded B) {p q k : ℕ} (hpd : p ≤ 5) (hq : q < 5) (hk : k < 4) :
    D.defect P (testTerm p q k (eval B)) = 0 := by
  let W := fun (i j : Fin 7) (b c : Fin 6) =>
    mono (p+i.val) (k+b.val+1) (q+j.val) (k+c.val) -
    mono (K:=K) (p+i.val) (k+b.val) (q+j.val) (k+c.val+1)
  have eq : testTerm p q k (eval B) = ∑ i, ∑ j, ∑ b, ∑ c, B i j b c • W i j b c := by
    funext u s v y
    simp only [testTerm,eval,OrderOne.Shift.val,mono,Finset.sum_apply,Pi.smul_apply,
      W,Pi.sub_apply,smul_eq_mul,mul_sum,pow_add,pow_one]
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
  rw [map_sub,D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),sub_zero,smul_zero]

private lemma diagonal_test [CharP K 2]
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    (hl : D.lift = lift D.matrix P)
    (div : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (sy : ∀ i j k l, B i j k l = B j i l k) (cap : Bounded B)
    (test : ∀ q k : ℕ, q < 5 → k < 4 → raw D q q k k (eval J) = 0)
    {p q k : ℕ} (hcase : p=q ∨ p=q+1) (hq : q < 5) (hk : k < 4) :
    D.quad D.matrix (testTerm p q k (eval B)) = 0 := by
  have ex := exchange ho adj hp cap (p:=p) (by omega) hq hk
  have eq : EvenStage.flip (testTerm p q k (eval B)) = testTerm q p k (eval B) := by
    funext u s v y
    change testTerm p q k (eval B) v y u s = _
    have es : eval B v y u s = eval B u s v y := by
      unfold eval OrderOne.Shift.val
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      rw [sy j i c b]; ring
    rw [testTerm,es,show y-s = s-y by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
    unfold testTerm mono; ring
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,eq,
    ← hl,sub_eq_zero] at ex
  rw [ex]
  change raw D p q k k (eval B) + raw D q p k k (eval B) = 0
  rcases hcase with rfl|rfl
  · exact CharTwo.add_self_eq_zero _
  have d : eval J = fun u s v y => (u-v)*eval B u s v y := funext fun u => funext fun s =>
    funext fun v => funext fun y => div u s v y
  rw [← CharTwo.sub_eq_add,PoleCoefficients.shift,← d]
  exact test q k hq hk

theorem first_alt [CharP K 2] (F : Fits D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) {P : Pairing K 9 10}
    (hp : Path P) (hl : D.lift = lift D.matrix P)
    (div : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (sy : ∀ i j k l, B i j k l = B j i l k)
    (cap : ∀ i j k l, B i j k l ≠ 0 → i.val ≤ 5 ∧ j.val ≤ 5 ∧ i.val+j.val ≤ 7 ∧
      k.val+l.val ≤ 6 ∧ i.val+l.val ≤ 5 ∧ k.val+j.val ≤ 5)
    (test : ∀ q k : ℕ, q < 5 → k < 4 → raw D q q k k (eval J) = 0) :
    Alt4 B := by
  have independent : Tri.Independent D.x := by
    intro i
    obtain ⟨δ,v,_⟩ := ind (fun j => if i=j then 1 else 0) 0
    exact ⟨δ,v⟩
  have z : ZeroCross (a:=4) (d:=5) D (eval B) := by
    intro p i q j pq ij bit
    have e := F.cross p i q j pq ij bit
    rw [div] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (D.hu.ne ij))
  let T := columnTour (a:=4) (d:=5) D adj
  have hz (j : Fin 10) (k : ℕ) (hk : k < 4) :
      response (T j) D.x (fun s y => eval B (D.u j) s (D.u j) y) k k = 0 := by
    let R := fun j => response (T j) D.x (fun s y => eval B (D.u j) s (D.u j) y) k k
    have E : (fun j => lagWt D.u j ^ 2 * R j) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hu
      intro t
      have H := diagonal_test ho adj hp hl div sy cap test
        (p:=t.val-t.val/2) (q:=t.val/2) (by omega) (by omega) hk
      rw [test_common (a:=4) (d:=5) D T (order_column (a:=4) (d:=5) D adj) z,
        show t.val-t.val/2+t.val/2=t.val by omega] at H
      exact H
    have nz : lagWt D.u j ≠ 0 := by rw [lagWt_eq_lagrangeWeight]; exact lagrangeWeight_ne_zero D.hu j
    exact (mul_eq_zero.mp (congrFun E j)).resolve_left (pow_ne_zero _ nz)
  have diag (j : Fin 10) (e : Fin 6) : traceCol B (D.u j) e e = 0 := by
    have st := ext_sym (n:=9) (trace_sym (J:=B) sy (D.u j))
    have bd : Tri.Bound (extendTri 9 (traceCol B (D.u j))) := by
      apply ext_bound
      intro b c ne
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
      have := cap i j b c (by intro e; simp [e] at hj)
      omega
    rw [← ext_apply (show 6 ≤ 9 by decide) (traceCol B (D.u j)) e e]
    apply Tri.diagonal_coeff D.hx st (T j)
    apply odd_alternating (a:=4) D.hx independent st bd (T j)
    intro k hk
    simpa only [response,ext_value (show 6 ≤ 9 by decide),trace_eq] using hz j k hk
  refine ⟨sy,?_⟩
  intro i e
  let A : Tri K 7 := fun f g => B f g e e
  have sym : Tri.Sym A := fun f g => sy f g e e
  have bound : Tri.Bound (extendTri 10 A) := by
    apply ext_bound
    intro f g ne
    have := cap f g e e ne
    omega
  change A i i = 0
  rw [← ext_apply (show 7 ≤ 10 by decide) A i i]
  apply Tri.diagonal_coeff D.hu (ext_sym sym) (ordered _)
  apply Tri.diagonal_polynomial D.hu (by omega) bound
  intro j
  rw [ext_value (show 7 ≤ 10 by decide)]
  exact diag j e

#print axioms first_alt
end
end Harborth.EvenStage.Ten
