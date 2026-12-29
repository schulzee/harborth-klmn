import EvenStageParts

namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

def Crossed (D : Data K (2*a) (2*d)) (J : Func K) :=
  ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    J (D.u i) (D.x p) (D.u j) (D.x q) = 0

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


#print axioms row_rep
end
end Harborth.EvenStage.OrderOne

