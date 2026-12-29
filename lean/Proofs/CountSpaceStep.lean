import CountSpace

/-! Card 224, Lemma 1. Division of vector polynomials at an evaluation
point. At a node, all constraints there disappear in the quotient. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module
variable {K ι α : Type} [Field K]
noncomputable section

def times (z : K) : (α → K[X]) →ₗ[K] (α → K[X]) where
  toFun p i := (X-C z)*p i
  map_add' p q := by funext i; simp [mul_add]
  map_smul' c p := by funext i; simp

lemma ev_times (z x : K) (p : α → K[X]) :
    ev x (times z p) = (x-z) • ev x p := by
  funext i
  change eval x ((X-C z)*p i) = (x-z)*eval x (p i)
  simp

lemma times_box (z : K) (p : α → K[X]) (h : ℕ) :
    times z p ∈ box K α (h+1) ↔ p ∈ box K α h := by
  rw [mem_box,mem_box]
  apply forall_congr'
  intro i
  change ((X-C z)*p i).degree < ↑(h+1) ↔ _
  by_cases hz : p i = 0
  · simp [hz]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (X_sub_C_ne_zero _) hz),
    ← natDegree_lt_iff_degree_lt hz,natDegree_mul (X_sub_C_ne_zero _) hz,natDegree_X_sub_C]
  omega

theorem step_of_iff (z : K) (S T : Submodule K (α → K[X])) [FiniteDimensional K T]
    (mul : ∀ p, times z p ∈ T ↔ p ∈ S) :
    finrank K (T.map (ev z)) + finrank K S = finrank K T := by
  let E := (ev z).domRestrict T
  let F : S →ₗ[K] LinearMap.ker E :=
    ((times z).comp S.subtype).codRestrict T (fun p => (mul _).mpr p.property)
      |>.codRestrict (LinearMap.ker E) (by
        intro p
        change ev z (times z p.val) = 0
        rw [ev_times,sub_self,zero_smul])
  have inj : Function.Injective F := by
    intro p q eq
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (X_sub_C_ne_zero z)
      (congrFun (congrArg (fun u : LinearMap.ker E => u.val.val) eq) i)
  have surj : Function.Surjective F := by
    intro q
    have zero : ev z q.val.val = 0 := q.property
    have dv (i : α) : X-C z ∣ q.val.val i := dvd_iff_isRoot.mpr (congrFun zero i)
    choose p hp using dv
    have eq : times z p = q.val.val := funext fun i => (hp i).symm
    exact ⟨⟨p,(mul p).mp (eq.symm ▸ q.val.property)⟩,Subtype.ext (Subtype.ext eq)⟩
  have h := E.finrank_range_add_finrank_ker
  rw [← (LinearEquiv.ofBijective F ⟨inj,surj⟩).finrank_eq] at h
  rw [← LinearMap.range_domRestrict]
  exact h

variable [Fintype α] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ) (z : K)

theorem step_at [DecidableEq K] :
    finrank K ((space y U (h+1)).map (ev z)) +
      finrank K (space y (fun j => if y j = z then ⊤ else U j) h) =
        finrank K (space y U (h+1)) := by
  apply step_of_iff
  intro p
  rw [mem_space,mem_space,times_box]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [ev_times]
  by_cases eq : y i = z
  · simp [eq]
  rw [if_neg eq,(U i).smul_mem_iff (sub_ne_zero.mpr eq)]

theorem step (hz : ∀ i, y i ≠ z) :
    finrank K ((space y U (h+1)).map (ev z)) +
      finrank K (space y U h) = finrank K (space y U (h+1)) := by
  classical
  have e : (fun j => if y j = z then ⊤ else U j) = U := funext fun j => if_neg (hz j)
  have q := step_at y U h z
  rwa [e] at q

lemma times_inside [Infinite K] (W : Submodule K (α → K)) (p : α → K[X]) :
    times z p ∈ inside W ↔ p ∈ inside W := by
  classical
  rw [mem_inside,mem_inside]
  refine ⟨?_,fun hp x => by rw [ev_times]; exact W.smul_mem _ (hp x)⟩
  intro hp t
  by_contra bad
  obtain ⟨g,hg,one⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[K] K) bad 1
  let R : K[X] := ∑ i : α, C (g (Pi.single i 1)) * p i
  have val (x : K) : R.eval x = g (ev x p) := by
    have ex : ev x p = ∑ i : α, (p i).eval x • (Pi.single i (1 : K) : α → K) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [ex,map_sum]
    simp only [R,eval_finsetSum,eval_mul,eval_C,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have zero : R = 0 := by
    apply eq_of_infinite_eval_eq _ _ ((Set.finite_singleton z).infinite_compl.mono ?_)
    intro x hx
    have mem := hp x
    rw [ev_times,W.smul_mem_iff (sub_ne_zero.mpr (show x ≠ z from hx))] at mem
    change R.eval x = eval x 0
    rw [val,eval_zero]
    exact LinearMap.congr_fun hg ⟨ev x p,mem⟩
  rw [← val,zero,eval_zero] at one
  exact zero_ne_one one

theorem step_inside [Infinite K] (W : Submodule K (α → K)) (hz : ∀ i, y i ≠ z) :
    finrank K ((space y U (h+1) ⊓ inside W).map (ev z)) +
      finrank K ↥(space y U h ⊓ inside W) = finrank K ↥(space y U (h+1) ⊓ inside W) := by
  apply step_of_iff
  intro p
  rw [Submodule.mem_inf,Submodule.mem_inf,times_inside,mem_space,mem_space,times_box]
  refine and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [ev_times,(U i).smul_mem_iff (sub_ne_zero.mpr (hz i))]

#print axioms step_at
#print axioms step
#print axioms step_inside
end
end Harborth.EvenStage.Positive.Filtration
