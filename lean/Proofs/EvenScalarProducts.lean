import EvenStagePathSquare

/-! Order-two version of the products, row pairing and half test in
EvenStageParts, EvenStageRep and EvenStagePathSquare. The caps on sums
are unchanged, but both slots have one more degree on each axis. -/
namespace Harborth.EvenStage.OrderTwo
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

abbrev Pair (a d : ℕ) := Slot a d 2 × Slot a d 2
abbrev Half (K : Type) (a d : ℕ) := Pair a d → K
def good (t : Pair a d) :=
  t.1.1.val + t.2.1.val + 2 ≤ 2*d ∧ t.1.2.val + t.2.2.val + 2 ≤ 2*a ∧
  t.1.1.val + t.2.2.val + 3 ≤ a+d ∧ t.1.2.val + t.2.1.val + 3 ≤ a+d
def supported (A : Half K a d) := ∀ t, A t ≠ 0 → good t
def basis (t : Pair a d) : Func K := mono t.1.1 t.1.2 t.2.1 t.2.2
def part (A : Half K a d) : Func K := ∑ t, A t • basis t

def Represents (A : Half K a d) (W : Func K) :=
  supported A ∧ ∀ u s v y, W u s v y = part A u s v y + part A v y u s

lemma part_expand (A : Half K a d) (u s v y : K) :
    part A u s v y = ∑ t, A t * basis t u s v y := by
  simp [part,Finset.sum_apply]

lemma product_zero (L : Func K →ₗ[K] K) (G : Func K)
    {A : Half K a d} {W : Func K} (rep : Represents A W)
    (hz : ∀ f e g h, f+g+4 ≤ 4*d → e+h+4 ≤ 4*a →
      f+h+5 ≤ 2*d+2*a → e+g+5 ≤ 2*d+2*a →
      L (fun u s v y => G u s v y * mono f e g h u s v y) = 0) :
    L (fun u s v y => G u s v y * W u s v y * part A u s v y) = 0 := by
  let T (r t : Pair a d) : Func K :=
    fun u s v y => G u s v y * (basis r u s v y * basis t u s v y)
  have term (r t : Pair a d) (hr : good r) (ht : good t) : L (T r t) = 0 := by
    have eq : T r t = fun u s v y => G u s v y *
        mono (r.1.1.val+t.1.1.val) (r.1.2.val+t.1.2.val)
          (r.2.1.val+t.2.1.val) (r.2.2.val+t.2.2.val) u s v y := by
      funext u s v y; simp only [T,basis,mono,pow_add]; ring
    unfold good at hr ht
    rw [eq]
    exact hz _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have eq : (fun u s v y => G u s v y * W u s v y * part A u s v y) =
      ∑ r, ∑ t, (A r*A t) • (T r t + T r.swap t) := by
    funext u s v y
    rw [rep.2,part_expand,part_expand,← Finset.sum_add_distrib]
    simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply,T,basis,mono,Prod.swap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hr : A r = 0
  · simp [hr]
  by_cases ht : A t = 0
  · simp [ht]
  have g := rep.1 r hr
  have g' : good r.swap := by dsimp [good,Prod.swap]; unfold good at g; omega
  rw [map_smul,map_add,term r t g (rep.1 t ht),term r.swap t g' (rep.1 t ht),add_zero,smul_zero]

lemma defect_half (D : Data K (2*a) (2*d)) {R : Pairing K (2*a) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path R)
    {A : Half K a d} {W : Func K} (rep : Represents A W) :
    D.defect R (fun u s v y => y*(u+v)*W u s v y*part A u s v y) = 0 := by
  apply product_zero _ (fun u _ v y => y*(u+v)) rep
  intro f e g h h1 h2 h3 h4
  exact D.defect_product ho adj hp (by omega) (by omega) h3 h4

lemma plain_part {u : Fin (2*d) → K} (hu : Function.Injective u)
    {A : Half K a d} {W : Func K} (rep : Represents A W) (s : K) :
    plain u s (fun x b v y => v*W x b v y*part A x b v y) = 0 := by
  apply product_zero _ (fun _ _ v _ => v) rep
  intro f e g h h1 _ _ _
  have eq : (fun x b v y : K => v * mono f e g h x b v y) = mono f e (g+1) h := by
    funext x b v y; unfold mono; ring
  rw [eq,plain_mono u hu s (by omega)]

open OrderOne (Tests restricted lifted tests Pmask Vmask Ftest square_as_quad Crossed)
variable [CharP K 2]
omit [CharP K 2] in
lemma symm_rep {A : Half K a d} {J : Func K} (rep : Represents A J) (u s v y : K) :
    J v y u s = J u s v y := by rw [rep.2,rep.2,add_comm]

lemma ordered_rep (u : Fin (2*d) → K) (hu : Function.Injective u) (s : K)
    {A : Half K a d} {J : Func K} (rep : Represents A J) (B : Fin (2*d) → Fin (2*d) → K)
    (adj : ∀ i j, i ≠ j → B i j + B j i = 1) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * B i j *
      ((u i + u j) * J (u i) s (u j) s * part A (u i) s (u j) s)) =
    ∑ i, ∑ j, factor u i j * B i j * J (u i) s (u j) s ^ 2 := by
  let V (i j) := u j * J (u i) s (u j) s * part A (u i) s (u j) s
  let C (i j) := lagWt u i * lagWt u j * B i j
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  trans (∑ i, ∑ j, C i j * V i j) + (∑ i, ∑ j, C i j * V j i)
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold C V factor
    rw [symm_rep rep (u i) s (u j) s,rep.2 (u i) s (u j) s,CharTwo.add_sq]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2,add_comm,add_left_comm]
  rw [Finset.sum_comm (f := fun i j => C i j * V j i)]
  trans plain u s (fun x b v y => v * J x b v y * part A x b v y)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp [V,rep.2,char2_add_self]
    have h : C i j + C j i = lagWt u i * lagWt u j := by
      unfold C
      rw [mul_comm (lagWt u j) (lagWt u i),← mul_add,adj i j e,mul_one]
    rw [← add_mul,h]
  exact plain_part hu rep s


lemma restricted_eq (D : Data K (2*a) (2*d)) (adj : Adjacency D.matrix)
    {A : Half K a d} {J : Func K} (rep : Represents A J) :
    restricted (D.tournaments adj) D.x D.u J =
      fun p i j => D.matrix p i p j * J (D.u i) (D.x p) (D.u j) (D.x p) := by
  funext p i j
  by_cases h : i = j
  · simp [h,restricted,rep.2,char2_add_self]
  simp only [restricted,Data.tournaments,Data.matrix,if_neg h]
  split <;> simp

theorem row_rep (D : Data K (2*a) (2*d)) (adj : Adjacency D.matrix)
    {A : Half K a d} {J : Func K} (rep : Represents A J) (hc : Crossed D J) :
    D.quad D.matrix (fun u s v y => y*(u+v)*J u s v y*part A u s v y) = rawS D.x D.u (restricted (D.tournaments adj) D.x D.u J) := by
  rw [restricted_eq D adj rep]
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,rawS]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · have h := ordered_rep D.u D.hu (D.x p) rep (fun i j => D.matrix p i p j)
      (fun i j ne => by simpa [ne,char2_sub_eq_add] using adj p i p j)
    refine Eq.trans ?_ ((congrArg (factor D.x p p * ·) h).trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      simp only [factor,lagWt_eq_lagrangeWeight]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Finset.mul_sum,mul_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have sq : D.matrix p i p j ^ 2 = D.matrix p i p j := by
        unfold Data.matrix; split <;> simp
      rw [sq]; ring
  · intro q _ ne
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases e : i = j
    · simp [e,char2_add_self]
    by_cases b : D.bit p i q j
    · simp [hc p i q j ne.symm e b]
    · simp [Data.matrix,b]



variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
def keyValue (F : Tests K) (m : Pair a d) :=
  gap F m.1.2 m.2.2 (m.1.1+1) m.2.1 + gap F m.1.2 m.2.2 m.1.1 (m.2.1+1)

omit [CharP K 2] in
lemma key_value (W : Func K) (m : Pair a d) :
    keyValue (Ftest D r t W) m = D.quad (lift D.matrix (root r t))
      (fun u s v y => (s+y)*(u+v)*W u s v y*basis m u s v y) := by
  simp only [keyValue,Ftest,gap,tests,rawF,lifted,Pmask,Vmask,powerWeight,
    Data.quad,LinearMap.coe_mk,AddHom.coe_mk,lift_root,lagWt_eq_lagrangeWeight,
    ← Finset.sum_add_distrib,basis,mono]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharP K 2] in
lemma half_zero {A : Half K a d} {W : Func K}
    (ok : ∀ m, A m ≠ 0 → keyValue (Ftest D r t W) m = 0) :
    D.quad (lift D.matrix (root r t)) (fun u s v y =>
      (s+y)*(u+v)*W u s v y*part A u s v y) = 0 := by
  let U (m : Pair a d) : Func K := fun u s v y =>
    (s+y)*(u+v)*W u s v y*basis m u s v y
  have eq : (fun u s v y => (s+y)*(u+v)*W u s v y*part A u s v y) = ∑ m, A m • U m := by
    funext u s v y
    simp only [U,part_expand,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases z : A m = 0
  · simp [z]
  rw [map_smul,smul_eq_mul]
  unfold U
  rw [← key_value,ok m z,mul_zero]

theorem square_rep (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {A : Half K a d} {W : Func K} (rep : Represents A W) (hc : Crossed D W)
    (ok : ∀ m, A m ≠ 0 → keyValue (Ftest D r t W) m = 0) :
    rawS D.x D.u (restricted (D.tournaments adj) D.x D.u W) =
      initialSquare D.x D.u (lifted D.x D.u (Pmask D r t) (Vmask D r) W) := by
  let G : Func K := fun u s v y => y*(u+v)*W u s v y*part A u s v y
  have eq : G + flip G = (fun u s v y => (s+y)*(u+v)*W u s v y*part A u s v y) +
      (fun u s v y => s*(u+v)*W u s v y^2) := by
    funext u s v y
    simp only [G,flip,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
    rw [symm_rep rep u s v y,rep.2,CharTwo.add_sq]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]
  have h := defect_half D ho adj (path_root r t) rep
  change D.defect (root r t) G = 0 at h
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply] at h
  rw [← map_add,eq,map_add,half_zero D r t ok,zero_add] at h
  rw [← row_rep D adj rep hc,square_as_quad]
  exact sub_eq_zero.mp h

#print axioms square_rep
end
end Harborth.EvenStage.OrderTwo

