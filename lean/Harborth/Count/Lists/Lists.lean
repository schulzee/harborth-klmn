import Mathlib
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments

/-!
# The count: lists and kernels: Lists
Paper: Section `sec:count`.
Parts: Space, Pool, Interp, Step, Bound, Generic, Graph, Project, Top, Sums, Intersection, Map,
Moment, Variance, Kernel, Square. Last result: `left_injective`.
-/

/-! ### Space -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module
variable {K ι α : Type} [Field K]
noncomputable section

def ev (z : K) : (α → K[X]) →ₗ[K] (α → K) where
  toFun p i := (p i).eval z
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem ev_apply (z : K) (p : α → K[X]) (i : α) : ev z p i = (p i).eval z := rfl

def box (K α : Type) [Field K] (h : ℕ) : Submodule K (α → K[X]) :=
  Submodule.pi Set.univ fun _ => degreeLT K h

@[simp] theorem mem_box {p : α → K[X]} {h : ℕ} :
    p ∈ box K α h ↔ ∀ i, (p i).degree < h := by
  simp [box,Submodule.mem_pi,mem_degreeLT]

def space (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ) :=
  box K α h ⊓ ⨅ i, (U i).comap (ev (y i))

@[simp] theorem mem_space {p : α → K[X]} {y : ι → K} {U : ι → Submodule K (α → K)} {h : ℕ} :
    p ∈ space y U h ↔ p ∈ box K α h ∧ ∀ i, ev (y i) p ∈ U i := by
  simp only [space,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]

def inside (W : Submodule K (α → K)) := ⨅ z : K, W.comap (ev z)
@[simp] theorem mem_inside {W : Submodule K (α → K)} {p : α → K[X]} :
    p ∈ inside W ↔ ∀ z, ev z p ∈ W := by
  simp only [inside,Submodule.mem_iInf,Submodule.mem_comap]

instance [Fintype α] (h : ℕ) : FiniteDimensional K (box K α h) := by
  let f : box K α h →ₗ[K] (α → degreeLT K h) :=
    { toFun := fun p i => ⟨p.val i,mem_degreeLT.mpr (mem_box.mp p.property i)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective f fun p q e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

instance [Fintype α] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ) :
    FiniteDimensional K (space y U h) :=
  FiniteDimensional.of_injective (Submodule.inclusion (show space y U h ≤ box K α h from inf_le_left))
    (Submodule.inclusion_injective _)

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Pool -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]

variable [DecidableEq K] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

abbrev loose (i : ι) := space y (fun j => if y j = y i then ⊤ else U j) h

def pool (S : Finset ι) := space y U h ⊔ S.sup (loose y U h)

omit [Fintype α] in
lemma pool_box (S : Finset ι) : pool y U h S ≤ box K α h := by
  exact _root_.sup_le inf_le_left (Finset.sup_le fun _ _ => inf_le_left)

instance pool_finite (S : Finset ι) : FiniteDimensional K (pool y U h S) :=
  FiniteDimensional.of_injective (Submodule.inclusion (pool_box y U h S))
    (Submodule.inclusion_injective _)

omit [Fintype α] in
lemma pool_ok (hy : Function.Injective y) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    pool y U h S ≤ (U i).comap (ev (y i)) := by
  refine _root_.sup_le (fun p hp => (mem_space.mp hp).2 i)
    (Finset.sup_le fun j hj => ?_)
  intro p hp
  have ne : y i ≠ y j := fun eq => hi (hy eq ▸ hj)
  have hz := (mem_space.mp hp).2 i
  rw [if_neg ne] at hz
  exact hz

theorem pool_dim (hy : Function.Injective y) (S : Finset ι) :
    (finrank K (pool y U h S) : ℤ) = finrank K (space y U h) +
      ∑ i ∈ S, ((finrank K (loose y U h i) : ℤ) - finrank K (space y U h)) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold pool; rw [Finset.sup_empty,sup_bot_eq]; simp
  | @insert i S hi ih =>
    have join : pool y U h (insert i S) = pool y U h S ⊔ loose y U h i := by
      unfold pool
      rw [Finset.sup_insert]
      ac_rfl
    have meet : pool y U h S ⊓ loose y U h i = space y U h := by
      apply le_antisymm
      · intro p hp
        refine mem_space.mpr ⟨pool_box y U h S hp.1,fun j => ?_⟩
        by_cases eq : y j = y i
        · rw [hy eq]; exact pool_ok y U h hy hi hp.1
        have hz := (mem_space.mp hp.2).2 j
        rwa [if_neg eq] at hz
      · refine le_inf le_sup_left ?_
        intro p hp
        obtain ⟨hb,hv⟩ := mem_space.mp hp
        refine mem_space.mpr ⟨hb,fun j => ?_⟩
        split
        · trivial
        exact hv j
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (pool y U h S) (loose y U h i)
    rw [meet] at eq
    rw [join,sum_insert hi]
    omega

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Interp -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
open scoped Classical
noncomputable section
variable {K ι α : Type} [Field K] [Fintype ι] {y : ι → K}
variable (hy : Function.Injective y)
include hy

private lemma reconstruct {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι) (a : α) :
    p a = Lagrange.interpolate univ y (fun i => ev (y i) p a) := by
  classical
  refine Lagrange.eq_interpolate hy.injOn ?_
  rw [card_univ]
  exact lt_of_lt_of_le (mem_box.mp hp a) (by exact_mod_cast le)

theorem box_zero_of_le {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι) (hz : ∀ i, ev (y i) p = 0) : p = 0 := by
  classical
  funext a
  rw [reconstruct hy hp le a]
  simp only [hz,Pi.zero_apply]
  exact map_zero _

theorem box_zero {p : α → K[X]} (hp : p ∈ box K α (Fintype.card ι))
    (hz : ∀ i, ev (y i) p = 0) : p = 0 :=
  box_zero_of_le hy hp le_rfl hz

theorem inside_of_nodes {p : α → K[X]} {h : ℕ}
    (hp : p ∈ box K α h) (le : h ≤ Fintype.card ι)
    {W : Submodule K (α → K)} (hw : ∀ i, ev (y i) p ∈ W) : p ∈ inside W := by
  apply mem_inside.mpr
  intro z
  have eq : ev z p = ∑ i, (Lagrange.basis univ y i).eval z • ev (y i) p := by
    funext a
    rw [ev_apply,reconstruct hy hp le a,Lagrange.interpolate_apply,eval_finsetSum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_mul,eval_C,mul_comm]
  rw [eq]
  exact W.sum_mem (fun i _ => W.smul_mem _ (hw i))

variable (U : ι → Submodule K (α → K))

theorem space_inside_eq (W : Submodule K (α → K)) {h : ℕ} (le : h ≤ Fintype.card ι) :
    space y U h ⊓ inside W = space y (fun i => U i ⊓ W) h := by
  ext p
  rw [Submodule.mem_inf,mem_space,mem_space]
  constructor
  · rintro ⟨⟨hp,hu⟩,hw⟩
    exact ⟨hp,fun i => ⟨hu i,mem_inside.mp hw _⟩⟩
  · rintro ⟨hp,hu⟩
    exact ⟨⟨hp,fun i => (hu i).1⟩,inside_of_nodes hy hp le (fun i => (hu i).2)⟩

def spaceEquiv (inj : Function.Injective y) : space y U (Fintype.card ι) ≃ₗ[K] (∀ i, U i) := by
  let F : space y U (Fintype.card ι) →ₗ[K] (∀ i, U i) :=
    { toFun := fun p i => ⟨ev (y i) p.val,(mem_space.mp p.property).2 i⟩
      map_add' := by intros; funext i; apply Subtype.ext; exact map_add (ev (y i)) _ _
      map_smul' := by intros; funext i; apply Subtype.ext; exact map_smul (ev (y i)) _ _ }
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hz
    apply Subtype.ext
    exact box_zero inj (mem_space.mp p.property).1
      (fun i => congrArg Subtype.val (congrFun hz i))
  · intro v
    let p := fun a => Lagrange.interpolate univ y (fun i => (v i).val a)
    have eq (i) : ev (y i) p = (v i).val := by
      funext a
      exact Lagrange.eval_interpolate_at_node (fun i => (v i).val a) inj.injOn (mem_univ i)
    have hp : p ∈ box K α (Fintype.card ι) := by
      refine mem_box.mpr fun a => ?_
      rw [← card_univ]
      exact Lagrange.degree_interpolate_lt _ inj.injOn
    exact ⟨⟨p,mem_space.mpr ⟨hp,fun i => by rw [eq]; exact (v i).property⟩⟩,
      funext fun i => Subtype.ext (eq i)⟩

variable [Fintype α]

theorem space_dim : finrank K (space y U (Fintype.card ι)) = ∑ i, finrank K (U i) := by
  rw [(spaceEquiv U hy).finrank_eq]
  exact finrank_pi_fintype K

theorem space_inside_dim (W : Submodule K (α → K)) :
    finrank K (space y U (Fintype.card ι) ⊓ inside W : Submodule K (α → K[X])) =
      ∑ i, finrank K (U i ⊓ W : Submodule K (α → K)) := by
  rw [space_inside_eq hy U W le_rfl,space_dim hy]

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Step -/
section
namespace Harborth.Lists.Positive.Filtration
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

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Bound -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]
variable [DecidableEq K] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

omit [Fintype α] [Fintype ι] in
theorem pool_eval (S : Finset ι) (z : K) (hz : ∀ i, y i ≠ z) :
    pool y U h S ≤ ((space y U (h+1)).map (ev z)).comap (ev z) := by
  have h1 (i : ι) (p : α → K[X]) (hp : p ∈ loose y U h i) :
      ev z p ∈ (space y U (h+1)).map (ev z) := by
    rw [← Submodule.smul_mem_iff _ (sub_ne_zero.mpr (hz i).symm),← ev_times]
    refine ⟨times (y i) p,mem_space.mpr ⟨(times_box ..).mpr (mem_space.mp hp).1,?_⟩,rfl⟩
    intro j
    rw [ev_times]
    by_cases eq : y j = y i
    · simp [eq]
    have := (mem_space.mp hp).2 j
    rw [if_neg eq] at this
    exact (U j).smul_mem _ this
  refine _root_.sup_le ?_ (Finset.sup_le fun i _ p hp => h1 i p hp)
  intro p hp
  obtain ⟨hb,hv⟩ := mem_space.mp hp
  refine ⟨p,mem_space.mpr ⟨mem_box.mpr fun i => ?_,hv⟩,rfl⟩
  exact (mem_box.mp hb i).trans (by exact_mod_cast Nat.lt_succ_self h)

theorem pool_bound [Infinite K] :
    (finrank K (pool y U h univ) : ℤ) ≤
      h*((finrank K (space y U (h+1)) : ℤ) - finrank K (space y U h)) := by
  let B := (Set.range y)ᶜ
  let _ : Infinite B := (Set.finite_range y).infinite_compl.to_subtype
  let z : Fin h → K := fun i => (Infinite.natEmbedding B i.val).val
  have inj : Function.Injective z := fun i j eq =>
    Fin.ext ((Infinite.natEmbedding B).injective (Subtype.ext eq))
  have hz (j : Fin h) (i : ι) : y i ≠ z j :=
    fun eq => (Infinite.natEmbedding B j.val).property ⟨i,eq⟩
  let V (i : Fin h) := (space y U (h+1)).map (ev (z i))
  let f : pool y U h univ →ₗ[K] ((i : Fin h) → V i) :=
    { toFun := fun p i => ⟨ev (z i) p.val,pool_eval y U h univ _ (hz i) p.property⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have fi : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply box_zero_of_le inj (pool_box y U h _ (Submodule.sub_mem _ p.property q.property))
      (by simp)
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (congrFun eq i)
  have le := LinearMap.finrank_le_finrank_of_injective fi
  rw [finrank_pi_fintype] at le
  have eq (i : Fin h) : (finrank K (V i) : ℤ) =
      (finrank K (space y U (h+1)) : ℤ) - finrank K (space y U h) := by
    unfold V
    have := step y U h _ (hz i)
    omega
  zify at le
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact le

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Generic -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
variable {K α : Type} [Field K] [Fintype α]
noncomputable section

private lemma linear_eval {β : Type} (A : (α → K) →ₗ[K] (β → K))
    (p : α → K[X]) (i : β) :
    ∃ f : K[X], ∀ z : K, f.eval z = A (ev z p) i := by
  classical
  refine ⟨∑ j, p j * C (A (Pi.single j 1) i),fun z => ?_⟩
  have decomp : ev z p = ∑ j, (p j).eval z • (Pi.single j 1 : α → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [decomp,map_sum]
  simp [eval_finsetSum,Finset.sum_apply]

variable (V : Submodule K (α → K[X])) (W : Submodule K (α → K)) (z₀ : K)

theorem generic_rank :
    ∃ bad : Finset K, ∀ z ∉ bad, finrank K ((V.map (ev z₀)).map W.mkQ) ≤
      finrank K ((V.map (ev z)).map W.mkQ) := by
  classical
  let S (z : K) := (V.map (ev z)).map W.mkQ
  let n := finrank K (S z₀)
  let b : S z₀ ≃ₗ[K] (Fin n → K) := (finBasis K (S z₀)).equivFun
  obtain ⟨π,hπ⟩ := (S z₀).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (S z₀).subtype_injective)
  let A := b.toLinearMap.comp π
  have pre (j : Fin n) : ∃ p ∈ V, A (W.mkQ (ev z₀ p)) = Pi.single j 1 := by
    let y := b.symm (Pi.single j 1)
    obtain ⟨v,⟨p,hp,rfl⟩,eq⟩ := y.property
    have fixed : π y.val = y := DFunLike.congr_fun hπ y
    refine ⟨p,hp,?_⟩
    rw [eq]
    change b (π y.val) = _
    rw [fixed]
    exact b.apply_symm_apply _
  choose p hp he using pre
  choose P hP using fun i j => linear_eval (A.comp W.mkQ) (p j) i
  let M : Matrix (Fin n) (Fin n) K[X] := Matrix.of P
  let B (z : K) := Matrix.of fun i j => A (W.mkQ (ev z (p j))) i
  have det (z : K) : M.det.eval z = (B z).det := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hP i j z
  have id0 : B z₀ = 1 := by
    ext i j
    simp only [B,Matrix.of_apply,he,Matrix.one_apply,Pi.single_apply]
  have nz : M.det ≠ 0 := by
    intro bad
    have h := det z₀
    rw [bad,eval_zero,id0,Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M.det.roots.toFinset,fun z hz => ?_⟩
  have nonzero : (B z).det ≠ 0 := by
    rw [← det]
    exact fun eq => hz (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr eq))
  let v (j : Fin n) : S z := ⟨W.mkQ (ev z (p j)),⟨_,⟨_,hp j,rfl⟩,rfl⟩⟩
  have li : LinearIndependent K v := by
    apply LinearIndependent.of_comp (A.comp (S z).subtype)
    exact Matrix.linearIndependent_cols_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (B z)).mpr (isUnit_iff_ne_zero.mpr nonzero))
  simpa only [Fintype.card_fin] using li.fintype_card_le_finrank

theorem exists_generic [Infinite K] (avoid : Finset K) :
    ∃ z ∉ avoid, finrank K ((V.map (ev z₀)).map W.mkQ) ≤
      finrank K ((V.map (ev z)).map W.mkQ) := by
  classical
  obtain ⟨bad,good⟩ := generic_rank V W z₀
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (avoid ∪ bad)
  exact ⟨z,fun h => hz (mem_union_left _ h),good z fun h => hz (mem_union_right _ h)⟩

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Graph -/
section
namespace Harborth.Lists.Positive.Filtration
open Module
variable {K α : Type} [Field K]
noncomputable section
variable (X Y : (α → K) →ₗ[K] (α → K))

def graph : Submodule K (Sum α α → K) where
  carrier := {v | X (v ∘ Sum.inl) = v ∘ Sum.inr}
  zero_mem' := map_zero X
  add_mem' := by
    intro v w hv hw
    exact (X.map_add (v ∘ Sum.inl) (w ∘ Sum.inl)).trans (congrArg₂ (· + ·) hv hw)
  smul_mem' := by
    intro c v hv
    exact (X.map_smul c (v ∘ Sum.inl)).trans (congrArg (c • ·) hv)

@[simp] theorem graph_mem {v : Sum α α → K} :
    v ∈ graph X ↔ X (v ∘ Sum.inl) = v ∘ Sum.inr := Iff.rfl

theorem graph_disjoint (inj : Function.Injective (X-Y)) : Disjoint (graph X) (graph Y) := by
  rw [Submodule.disjoint_def]
  intro v hx hy
  have h : v ∘ Sum.inl = 0 := by
    apply inj
    rw [map_zero,LinearMap.sub_apply,sub_eq_zero]
    exact (graph_mem X |>.mp hx).trans (graph_mem Y |>.mp hy).symm
  have k : v ∘ Sum.inr = 0 := by rw [← (graph_mem X).mp hx,h,map_zero]
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i => exact congrFun k i

def graph_inter_equiv :
    ↥(graph X ⊓ graph Y) ≃ₗ[K] LinearMap.ker (X-Y) where
  toFun v := ⟨v.val ∘ Sum.inl,by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact ((graph_mem X).mp v.property.1).trans ((graph_mem Y).mp v.property.2).symm⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  invFun u := ⟨Sum.elim u.val (X u.val),by
    have h := u.property
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at h
    exact ⟨rfl,h.symm⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun ((graph_mem X).mp v.property.1) i
  right_inv _ := rfl

variable [Fintype α]

theorem graph_inter :
    finrank K ↥(graph X ⊓ graph Y) + finrank K (LinearMap.range (X-Y)) = Fintype.card α := by
  rw [(graph_inter_equiv X Y).finrank_eq,add_comm,
    LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]

theorem graph_dim : finrank K (graph X) = Fintype.card α := by
  have h := graph_inter X X
  rw [inf_idem,sub_self,LinearMap.range_zero,finrank_bot,add_zero] at h
  exact h

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Project -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
variable {K ι α : Type} [Field K] [Fintype α]

private lemma projected (V W : Submodule K (α → K)) :
    finrank K (V.map W.mkQ) + finrank K ↥(V ⊓ W) = finrank K V := by
  have h := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq V,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype,
    Submodule.ker_mkQ] at h
  exact h

variable [Infinite K] [Fintype ι] (y : ι → K) (U : ι → Submodule K (α → K)) (h : ℕ)

/-- Only disjointness at the chosen node is needed. -/
theorem project_at (i : ι) (W : Submodule K (α → K)) (disj : Disjoint (U i) W) :
    finrank K ((space y U (h+1)).map (ev (y i))) +
      finrank K ↥(space y U (h+1) ⊓ inside W) + finrank K (space y U h) ≤
    finrank K (space y U (h+1)) + finrank K ↥(space y U h ⊓ inside W) := by
  classical
  let V := space y U (h+1)
  have sub : V.map (ev (y i)) ≤ U i := by
    rintro _ ⟨p,hp,rfl⟩
    exact (mem_space.mp hp).2 i
  have node := projected (V.map (ev (y i))) W
  rw [(disj.mono_left sub).eq_bot,finrank_bot,add_zero] at node
  obtain ⟨z,hz,cmp⟩ := exists_generic V W (y i) (univ.image y)
  rw [node] at cmp
  have away (j : ι) : y j ≠ z := fun e => hz (mem_image.mpr ⟨j,mem_univ j,e⟩)
  have inc : (V ⊓ inside W).map (ev z) ≤ V.map (ev z) ⊓ W := by
    rintro _ ⟨p,⟨hp,hq⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,mem_inside.mp hq z⟩
  have small := Submodule.finrank_mono inc
  have split := projected (V.map (ev z)) W
  have whole := step y U h z away
  have part := step_inside y U h z W away
  unfold V at *
  omega

theorem project (W : ι → Submodule K (α → K)) (disj : ∀ i, Disjoint (U i) (W i)) (i : ι) :
    finrank K ((space y U (h+1)).map (ev (y i))) +
      finrank K ↥(space y U (h+1) ⊓ inside (W i)) + finrank K (space y U h) ≤
    finrank K (space y U (h+1)) + finrank K ↥(space y U h ⊓ inside (W i)) :=
  project_at y U h i (W i) (disj i)

end Harborth.Lists.Positive.Filtration
end

/-! ### Top -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
variable {K ι α : Type} [Field K]
noncomputable section
variable (y : ι → K) (U : ι → Submodule K (α → K))

theorem space_zero : space y U 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  change p = 0
  funext i
  have lt := mem_box.mp (mem_space.mp hp).1 i
  by_contra ne
  have nz : p i ≠ 0 := ne
  exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt nz).mpr lt)

theorem space_mono : Monotone (space y U) := by
  intro h k le p hp
  obtain ⟨b,u⟩ := mem_space.mp hp
  exact mem_space.mpr ⟨mem_box.mpr fun i => lt_of_lt_of_le (mem_box.mp b i)
    (by exact_mod_cast le),u⟩

variable [Fintype ι]

theorem top_image (z : K) (hz : ∀ i, y i ≠ z) :
    (space y U (Fintype.card ι + 1)).map (ev z) = ⊤ := by
  classical
  let Q : K[X] := ∏ i, (X - C (y i))
  have deg : Q.natDegree = Fintype.card ι := by simp [Q]
  have nz : Q.eval z ≠ 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i).symm
  have zero (i) : Q.eval (y i) = 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  apply eq_top_iff.mpr
  intro v _
  let p : α → K[X] := fun a => C (v a / Q.eval z) * Q
  refine ⟨p,mem_space.mpr ⟨mem_box.mpr ?_,?_⟩,?_⟩
  · intro i
    apply lt_of_le_of_lt degree_le_natDegree
    have le : (p i).natDegree ≤ Fintype.card ι :=
      natDegree_mul_le.trans (by rw [natDegree_C,deg,zero_add])
    exact_mod_cast Nat.lt_succ_of_le le
  · intro i
    have eq : ev (y i) p = 0 := by funext a; simp [p,zero]
    rw [eq]
    exact Submodule.zero_mem _
  · funext a
    simp [p,div_mul_cancel₀ _ nz]

variable [Fintype α] [Infinite K]

omit [Field K] in
private theorem off_node : ∃ z : K, ∀ i, y i ≠ z := by
  obtain ⟨z,hz⟩ := (Set.finite_range y).infinite_compl.nonempty
  exact ⟨z,fun i eq => hz ⟨i,eq⟩⟩

theorem gain_mono : Monotone (fun h : ℕ =>
    (finrank K (space y U (h+1)) : ℤ) - (finrank K (space y U h) : ℤ)) := by
  obtain ⟨z,hz⟩ := off_node y
  intro h k le
  have lo := step y U h z hz
  have hi := step y U k z hz
  have ord := Submodule.finrank_mono
    (Submodule.map_mono (f:=ev z) (space_mono y U (show h+1 ≤ k+1 by omega)))
  dsimp only
  omega

theorem gain_top :
    (finrank K (space y U (Fintype.card ι+1)) : ℤ) -
      (finrank K (space y U (Fintype.card ι)) : ℤ) = (Fintype.card α : ℤ) := by
  obtain ⟨z,hz⟩ := off_node y
  have eq := step y U (Fintype.card ι) z hz
  rw [top_image y U z hz,finrank_top,finrank_pi] at eq
  omega

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Sums -/
section
namespace Harborth.Lists.Positive.Filtration
open Finset
variable (D : ℕ → ℤ)

def k (h : ℕ) := D (h+1) - D h

def w : ℕ → ℤ
  | 0 => k D 0
  | e+1 => k D (e+1) - k D e

theorem sum_w (n : ℕ) : ∑ e ∈ range (n+1), w D e = k D n := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [sum_range_succ,ih,w]; abel

variable (h0 : D 0 = 0)
include h0

theorem sum_ew (n : ℕ) :
    ∑ e ∈ range (n+1), (e:ℤ) * w D e = n * k D n - D n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ,ih,w,Nat.cast_succ]
    unfold k
    ring

theorem reconstruct_D {h n : ℕ} (le : h ≤ n) :
    D h = ∑ e ∈ range (n+1), max ((h:ℤ)-e) 0 * w D e := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ le)) (by
    intro e _ out
    rw [max_eq_right (by simp only [mem_range] at out; omega),zero_mul])]
  calc
    D h = h * (∑ e ∈ range (h+1), w D e) - ∑ e ∈ range (h+1), (e:ℤ) * w D e := by
      rw [sum_w,sum_ew D h0]; ring
    _ = _ := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun e he => ?_
      rw [max_eq_left (by simp only [mem_range] at he; omega),sub_mul]

theorem sum_variance (n : ℕ) :
    (∑ h ∈ range n, ((h:ℤ) * k D h - D h)) =
      ∑ e ∈ range (n+1), (e:ℤ) * (n-e) * w D e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← sum_ew D h0 n,← sum_add_distrib,
      sum_range_succ (n:=n+1),sub_self,mul_zero,zero_mul,add_zero]
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.cast_succ]
    ring

end Harborth.Lists.Positive.Filtration
end

/-! ### Intersection -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]

variable (y : ι → K) (U : ι → Submodule K (α → K))
def D (h : ℕ) : ℤ := finrank K (space y U h)
def part (W : Submodule K (α → K)) (h : ℕ) : ℤ :=
  finrank K (space y U h ⊓ inside W : Submodule K (α → K[X]))

omit [Fintype ι] in
lemma D_zero : D y U 0 = 0 := by simp [D,space_zero]
omit [Fintype ι] in
lemma part_zero (W : Submodule K (α → K)) : part y U W 0 = 0 := by
  simp [part,space_zero]

variable [Infinite K] (hy : Function.Injective y) (W : ι → Submodule K (α → K))
    (disj : ∀ i, Disjoint (U i) (W i))
include hy disj

theorem level (h : ℕ) :
    ∑ i, (part y U (W i) (h+1) - part y U (W i) h) ≤
      h*k (D y U) h - D y U h := by
  classical
  have bound := pool_bound y U h
  rw [pool_dim y U h hy univ] at bound
  refine le_trans ?_ (show (∑ i, ((finrank K (loose y U h i) : ℤ) -
      finrank K (space y U h))) ≤ h*k (D y U) h - D y U h by unfold k D; omega)
  apply sum_le_sum
  intro i _
  have cmp := project y U h W disj i
  have eq := step_at y U h (y i)
  unfold part loose
  omega

theorem intersection :
    ∑ i, ∑ j, (finrank K (U j ⊓ W i : Submodule K (α → K)) : ℤ) ≤
      ∑ e ∈ range (Fintype.card ι+1), (e:ℤ)*(Fintype.card ι-e)*w (D y U) e := by
  rw [← sum_variance _ (D_zero y U)]
  have le := sum_le_sum (s:=range (Fintype.card ι)) (fun h _ => level y U hy W disj h)
  rw [sum_comm] at le
  refine le_trans (le_of_eq (sum_congr rfl ?_)) le
  intro i _
  rw [sum_range_sub (part y U (W i)),part_zero,sub_zero]
  unfold part
  rw [space_inside_dim hy U, Nat.cast_sum]

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Map -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]
open Harborth.Detectors
variable {n : ℕ} (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

def moments (q J : ℕ) : box K α q →ₗ[K] (Fin J → α → K) where
  toFun p t a := ∑ i, lagrangeWeight y i * y i ^ t.val * X i (ev (y i) p.val) a
  map_add' := by
    intro p q
    funext t a
    simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c p
    funext t a
    simp [mul_sum,mul_left_comm]

def nullity (q J : ℕ) : ℤ := finrank K (LinearMap.ker (moments y X q J))

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Moment -/
section
namespace Harborth.Lists.Positive.Filtration
open Harborth.Detectors Harborth.Tournaments Polynomial Finset
variable {K ι : Type} [Field K] {N : ℕ}

theorem moment_iff_fin {y : Fin N → K} (hy : Function.Injective y)
    (f : Fin N → K) (J : ℕ) :
    (∀ t < J, ∑ i, lagrangeWeight y i * y i ^ t * f i = 0) ↔
    ∃ P : K[X], P.degree < ↑(N-J) ∧ ∀ i, P.eval (y i) = f i := by
  constructor
  · intro hz
    by_cases all : N ≤ J
    · have z : (fun i => lagrangeWeight y i * f i) = 0 := by
        apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy
        intro i
        exact Eq.trans (sum_congr rfl fun j _ => mul_right_comm _ _ _) (hz i.val (by omega))
      refine ⟨0,by simp,fun i => ?_⟩
      rw [eval_zero]
      exact ((mul_eq_zero.mp (congrFun z i)).resolve_left (lagrangeWeight_ne_zero hy i)).symm
    by_cases h : J = 0
    · subst J
      refine ⟨Lagrange.interpolate univ y f,?_,fun i =>
        Lagrange.eval_interpolate_at_node f hy.injOn (mem_univ i)⟩
      simpa using Lagrange.degree_interpolate_lt f (s:=univ) hy.injOn
    obtain ⟨P,hP,hf⟩ := Harborth.Interpolation.interpolate_null hy
      (b:=N-J-1) (by omega) f (fun t ht => hz t (by omega))
    refine ⟨P,?_,hf⟩
    by_cases z : P = 0
    · simp [z]
    exact (natDegree_lt_iff_degree_lt z).mp (by omega)
  · rintro ⟨P,hP,hf⟩ t ht
    by_cases z : P = 0
    · simp [← hf,z]
    have deg := (natDegree_lt_iff_degree_lt z).mpr hP
    have small : (X^t * P).natDegree ≤ N-2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    simpa only [eval_mul,eval_pow,eval_X,hf,mul_assoc] using
      sum_lagrange_eq_zero hy (by omega) small

variable [Fintype ι] [DecidableEq ι]

theorem moment_iff {y : ι → K} (hy : Function.Injective y) (f : ι → K) (J : ℕ) :
    (∀ t < J, ∑ i, lagWt y i * y i ^ t * f i = 0) ↔
    ∃ P : K[X], P.degree < ↑(Fintype.card ι-J) ∧ ∀ i, P.eval (y i) = f i := by
  let e := (Fintype.equivFin ι).symm
  have wt (i) : lagrangeWeight (y ∘ e) i = lagWt y (e i) := by
    rw [← lagWt_eq_lagrangeWeight]
    unfold lagWt
    congr 1
    exact prod_equiv e (by simp) (fun _ _ => rfl)
  have sums (t : ℕ) :
      (∑ i, lagWt y i * y i ^ t * f i) =
      ∑ i, lagrangeWeight (y ∘ e) i * (y ∘ e) i ^ t * (f ∘ e) i := by
    rw [← e.sum_comp]
    simp only [wt,Function.comp_apply]
  simp_rw [sums]
  rw [moment_iff_fin (hy.comp e.injective) (f ∘ e) J]
  exact exists_congr fun P => and_congr_right fun _ =>
    (e.surjective.forall (p:=fun i => P.eval (y i) = f i)).symm

end Harborth.Lists.Positive.Filtration
end

/-! ### Variance -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]
variable [Infinite K] (y : ι → K) (U : ι → Submodule K (α → K))

theorem weight_nonneg (e : ℕ) : 0 ≤ w (D y U) e := by
  cases e with
  | zero => rw [w,k,D_zero,sub_zero]; unfold D; positivity
  | succ e =>
    rw [w]
    exact sub_nonneg.mpr (gain_mono y U (Nat.le_succ e))

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Kernel -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α]
variable {n : ℕ} (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

def left : (Sum α α → K[X]) →ₗ[K] (α → K[X]) where
  toFun p := p ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
theorem projection (hy : Function.Injective y) {q J h : ℕ} (hq : q ≤ h) (hj : n-J ≤ h) :
    (LinearMap.ker (moments y X q J)).map (box K α q).subtype ≤
      (space y (fun i => graph (X i)) h).map left := by
  rintro _ ⟨p,hp,rfl⟩
  have each (a : α) := (moment_iff_fin hy (fun i => X i (ev (y i) p.val) a) J).mp
    (fun t ht => congrFun (congrFun (LinearMap.mem_ker.mp hp) ⟨t,ht⟩) a)
  choose Q deg vals using each
  refine ⟨Sum.elim p.val Q,mem_space.mpr ⟨mem_box.mpr ?_,?_⟩,rfl⟩
  · rintro (a|a)
    · exact lt_of_lt_of_le (mem_box.mp p.property a) (by exact_mod_cast hq)
    exact lt_of_lt_of_le (deg a) (by exact_mod_cast hj)
  intro i
  rw [graph_mem]
  exact funext fun a => (vals a i).symm

end
end Harborth.Lists.Positive.Filtration
end

/-! ### Square -/
section
namespace Harborth.Lists.Positive.Filtration
open Polynomial Module
noncomputable section
variable {K α : Type} [Field K] {n H : ℕ}
variable (y : Fin n → K) (X : Fin n → (α → K) →ₗ[K] (α → K))

theorem left_injective (hy : Function.Injective y) (le : H ≤ n) :
    Function.Injective (left.domRestrict (space y (fun i => graph (X i)) H)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p zero
  obtain ⟨b,g⟩ := mem_space.mp p.property
  apply Subtype.ext
  apply box_zero_of_le hy b (by simpa using le)
  intro i
  have z : ev (y i) p.val ∘ Sum.inl = 0 := by
    change ev (y i) (left p.val) = 0
    change left p.val = 0 at zero
    rw [zero,map_zero]
  have w := (graph_mem _).mp (g i)
  rw [z,map_zero] at w
  funext j
  cases j with
  | inl a => exact congrFun z a
  | inr a => exact congrFun w.symm a

end
end Harborth.Lists.Positive.Filtration
end
