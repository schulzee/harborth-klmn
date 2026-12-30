import Mathlib
import Harborth.Tools.Formula
import Harborth.Tools.Detectors
import Harborth.Tools.Balanced
import Harborth.Tools.Moments
import Harborth.Tables.Cycles
import Harborth.UpperBound.Placement
import Harborth.UpperBound.GeneralPosition
import Harborth.UpperBound.Segments
import Harborth.UpperBound.AffineArcs
import Harborth.Tables.Field

/-!
# Algebraic tools: Split
Paper: Section `sec:tools`.
Parts: Projection, Reduction, Select, Basis, Minor, Generic, Specialization. Last result:
`specialize`.
-/

/-! ### Projection -/
section
namespace Harborth.Splitting.Projection
open Module LinearMap
noncomputable section
variable {K W U V Z : Type} [Field K]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

variable [FiniteDimensional K W]

lemma count (π : W →ₗ[K] V) (S : Submodule K W) :
    finrank K (S.map π) + finrank K (S ⊓ ker π : Submodule K W) = finrank K S := by
  have eq : (ker (π.comp S.subtype)).map S.subtype = S ⊓ ker π := by
    ext x
    constructor
    · rintro ⟨y,e,rfl⟩
      exact ⟨y.property,mem_ker.mpr (mem_ker.mp e)⟩
    rintro ⟨xS,h⟩
    exact ⟨⟨x,xS⟩,mem_ker.mpr (mem_ker.mp h),rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq ]
  have eqr : range (π.comp S.subtype) = S.map π := by rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← eqr]
  exact (π.comp S.subtype).finrank_range_add_finrank_ker

end
end Harborth.Splitting.Projection
end

/-! ### Reduction -/
section
namespace Harborth.Splitting.Trace
open Harborth.Lists.OrderOne.Shift Module Polynomial LinearMap
open scoped nonZeroDivisors
noncomputable section
variable {K I : Type} [Field K]
set_option maxHeartbeats 2200000

def red (S : Submodule (Fr K) (I → Fr K)) : Submodule K (I → K) where
  carrier := {x | ∃ f : I → K[X], (fun i => inc (f i)) ∈ S ∧ ∀ i, (f i).coeff 0 = x i}
  zero_mem' := ⟨fun _ => 0,by simp only [map_zero];exact S.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨f,hf,fx⟩ ⟨g,hg,gy⟩
    exact ⟨fun i => f i + g i,by simp only [map_add];exact S.add_mem hf hg,
      fun i => by simp [fx,gy]⟩
  smul_mem' := by
    rintro r x ⟨f,hf,fx⟩
    exact ⟨fun i => C r * f i,by simp only [map_mul];exact S.smul_mem (inc (C r)) hf,
      fun i => by simp [fx]⟩

lemma first_coeff (S : Submodule (Fr K) (I → Fr K)) (f : I → K[X])
    (hf : (fun i => inc (f i)) ∈ S) (j : I) (n : ℕ) (nz : (f j).coeff n ≠ 0) :
    ∃ g : I → K[X], (fun i => inc (g i)) ∈ S ∧ ∃ i, (g i).coeff 0 ≠ 0 := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,j,nz⟩
  | succ n ih =>
    by_cases all : ∀ i, (f i).coeff 0 = 0
    · choose g hg using fun i => X_dvd_iff.mpr (show (f i).coeff 0 = 0 from all i)
      have h : inc (X : K[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr X_ne_zero
      apply ih g
      · have eq : (fun i => inc (g i)) = (inc (X : K[X]))⁻¹ • (fun i => inc (f i)) := by
          funext i
          simp [hg,map_mul]
        rw [eq]
        exact S.smul_mem _ hf
      rwa [hg,coeff_X_mul] at nz
    push Not at all
    exact ⟨f,hf,all⟩

lemma pivot [Fintype I] (S : Submodule (Fr K) (I → Fr K)) (ne : S ≠ ⊥) :
    ∃ g : I → K[X], (fun i => inc (g i)) ∈ S ∧ ∃ i, (g i).coeff 0 ≠ 0 := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰ x
  have nd : inc (d:K[X]) ≠ 0 := (map_ne_zero_iff _ inc_inj).mpr (nonZeroDivisors.ne_zero d.property)
  have e (i) : ∃ p : K[X], inc p = inc (d:K[X]) * x i := by
    obtain ⟨p,hp⟩ := hd i
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose f hf using e
  have h : (fun i => inc (f i)) ∈ S := by simp only [hf];exact S.smul_mem (inc (d:K[X])) hx
  by_contra bad
  apply nz
  funext i
  have z : f i = 0 := by
    ext n
    rw [coeff_zero]
    by_contra w
    exact bad (first_coeff S f h i n w)
  exact (mul_eq_zero.mp ((hf i).symm.trans (by rw [z,map_zero]))).resolve_left nd

def cut (S : Submodule K (I → K)) (i : I) : Submodule K (I → K) :=
  S ⊓ ker (LinearMap.proj i)

lemma cut_red (S : Submodule (Fr K) (I → Fr K)) (f : I → K[X])
    (hf : (fun i => inc (f i)) ∈ S) (i : I) (nz : (f i).coeff 0 ≠ 0) :
    red (cut S i) = cut (red S) i := by
  ext x
  constructor
  · rintro ⟨g,⟨hg,z⟩,e⟩
    have w : g i = 0 := inc_inj ((mem_ker.mp z).trans (map_zero _).symm)
    exact ⟨⟨g,hg,e⟩,mem_ker.mpr (show x i = 0 by rw [← e,w,coeff_zero])⟩
  rintro ⟨⟨g,hg,e⟩,z⟩
  have zero : x i = 0 := mem_ker.mp z
  let r := (f i).coeff 0
  refine ⟨fun j => C r⁻¹ * (f i*g j - g i*f j),⟨?_,?_⟩,?_⟩
  · simp only [map_mul,map_sub]
    exact S.smul_mem (inc (C r⁻¹)) (S.sub_mem (S.smul_mem (inc (f i)) hg) (S.smul_mem (inc (g i)) hf))
  · apply mem_ker.mpr
    simp [mul_comm]
  intro j
  rw [coeff_C_mul,coeff_sub]
  have mul0 (a b : K[X]) : (a*b).coeff 0 = a.coeff 0 * b.coeff 0 := map_mul constantCoeff a b
  rw [mul0,mul0,e,e,zero,zero_mul,sub_zero]
  exact inv_mul_cancel_left₀ nz _

variable [Fintype I]

lemma cut_count (S : Submodule K (I → K)) (x : I → K) (hx : x ∈ S) (i : I) (ne : x i ≠ 0) :
    1 + finrank K (cut S i) = finrank K S := by
  have e : S.map (LinearMap.proj i) = ⊤ := by
    apply top_unique
    intro y _
    exact ⟨(y / x i) • x,S.smul_mem _ hx,show y / x i * x i = y from div_mul_cancel₀ _ ne⟩
  have h := Projection.count (LinearMap.proj i) S
  rw [e,finrank_top,finrank_self] at h
  exact h

theorem rank_red (S : Submodule (Fr K) (I → Fr K)) :
    finrank K (red S) = finrank (Fr K) S := by
  by_cases ne : S = ⊥
  · subst S
    have z : red (⊥ : Submodule (Fr K) (I → Fr K)) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro x ⟨f,hf,e⟩
      have eq : (fun i => inc (f i)) = 0 := hf
      show x = 0
      funext i
      have h : f i = 0 := inc_inj ((congrFun eq i).trans (map_zero _).symm)
      rw [← e,h,coeff_zero]; rfl
    simp [z]
  obtain ⟨f,hf,i,nz⟩ := pivot S ne
  have gi := cut_count S _ hf i (show inc (f i) ≠ 0 by
    rw [map_ne_zero_iff _ inc_inj];intro e;exact nz (by rw [e,coeff_zero]))
  have ri := cut_count (red S) (fun j => (f j).coeff 0) ⟨f,hf,fun _ => rfl⟩ i nz
  rw [← cut_red S f hf i nz,rank_red (cut S i)] at ri
  omega
termination_by finrank (Fr K) S
decreasing_by omega

end
end Harborth.Splitting.Trace
end

/-! ### Select -/
section
namespace Harborth.Splitting.Select
open Finset Matrix
noncomputable section
variable {K ι E : Type} [Field K] [Fintype ι] [DecidableEq ι] [DecidableEq E]
set_option maxHeartbeats 1800000

lemma sparse {F : Type} [DecidableEq F] (S : Finset E) (all : Finset F)
    (support : F → Finset E) (d : ℕ) (small : ∀ f, (support f).card ≤ d) (w : F → K)
    (h : ∀ T ⊆ S, T.card ≤ d → ∑ f ∈ all with support f ⊆ T, w f = 0) :
    ∑ f ∈ all with support f ⊆ S, w f = 0 := by
  let v (T : Finset E) := ∑ f ∈ all with support f = T, w f
  have eq (U : Finset E) : (∑ f ∈ all with support f ⊆ U, w f) = ∑ T ∈ U.powerset, v T := by
    have sub : ∀ f ∈ all.filter (fun f => support f ⊆ U), support f ∈ U.powerset :=
      fun _ hf => mem_powerset.mpr (mem_filter.mp hf).2
    rw [← sum_fiberwise_of_maps_to sub w]
    refine sum_congr rfl fun T hT => ?_
    unfold v
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.symm ▸ mem_powerset.mp hT⟩,e.2⟩⟩
  have zero (U : Finset E) (su : U ⊆ S) : v U = 0 := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases le : U.card ≤ d
      · have z := h U su le
        rw [eq,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))] at z
        · exact z
        intro T ht ne
        have sub := mem_powerset.mp ht
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (sub.trans su)
      refine sum_eq_zero fun f hf => ?_
      have h := (mem_filter.mp hf).2
      have := small f
      rw [h] at this
      contradiction
  rw [eq]
  exact sum_eq_zero fun _ e => zero _ (mem_powerset.mp e)

def mat (A : ι → ι → E → K) (S : Finset E) : Matrix ι ι K :=
  Matrix.of fun i j => ∑ e ∈ S, A i j e

theorem select (A : ι → ι → E → K) (S : Finset E) (h : (mat A S).det ≠ 0) :
    ∃ T ⊆ S, T.card ≤ Fintype.card ι ∧ (mat A T).det ≠ 0 := by
  classical
  let F := Equiv.Perm ι × (ι → ↥S)
  let support (f : F) := univ.image (fun i => (f.2 i).val)
  let w (f : F) := ((Equiv.Perm.sign f.1 : ℤ) : K) * ∏ i, A (f.1 i) i (f.2 i)
  have eq (T : Finset E) (ht : T ⊆ S) :
      (mat A T).det = ∑ f ∈ univ with support f ⊆ T, w f := by
    have term (i j) : (mat A T) i j = ∑ e : ↥S, if e.val ∈ T then A i j e else 0 := by
      rw [show (mat A T) i j = ∑ e ∈ T, A i j e from rfl,
        Finset.univ_eq_attach, Finset.sum_attach S (fun e => if e ∈ T then A i j e else 0), ← sum_filter, show S.filter (· ∈ T) = T from by ext e; simp; exact fun h => ht h]
    simp only [det_apply',term,prod_univ_sum,Fintype.piFinset_univ,mul_sum]
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun f _ => ?_
    simp only [w,support,image_subset_iff,mem_univ,true_implies]
    split
    next e => simp only [if_pos (e _)]
    next e =>
      push Not at e
      obtain ⟨i,hi⟩ := e
      rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
  by_contra! bad
  apply h
  rw [eq S (Subset.refl _)]
  apply sparse S univ support (Fintype.card ι) (fun f => card_image_le.trans (by simp)) w
  intro T ht le
  rw [← eq T ht]
  exact bad T ht le
end
end Harborth.Splitting.Select
end

/-! ### Basis -/
section
namespace Harborth.Splitting.Select
open Finset Matrix Module
noncomputable section
variable {K ι E V : Type} [Field K] [Fintype ι] [Fintype V] [Fintype E]
set_option maxHeartbeats 1600000

lemma left [DecidableEq ι] (M : Matrix V ι K) (inj : Function.Injective M.mulVec) :
    ∃ R : Matrix ι V K, R * M = 1 := by
  classical
  obtain ⟨g,hg⟩ := M.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  have eq := congrArg LinearMap.toMatrix' hg
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,LinearMap.toMatrix'_toLin'] using eq

theorem choose_cells (B : Matrix V E K) (F : Matrix E ι K)
    (inj : Function.Injective (B * F).mulVec) :
    ∃ S : Finset E, Function.Injective (B.submatrix id (Subtype.val : ↥S → E)).mulVec ∧
      Function.Injective (F.submatrix (Subtype.val : ↥S → E) id).mulVec := by
  classical
  obtain ⟨R,e⟩ := left _ inj
  let A := fun i j k => (R * B) i k * F k j
  have det : (mat A univ).det ≠ 0 := by
    have eq : mat A univ = (R * B) * F := by ext i j; rfl
    rw [eq,Matrix.mul_assoc,e,det_one]
    exact one_ne_zero
  obtain ⟨S,_,card,ne⟩ := select A _ det
  let U := B.submatrix id (Subtype.val : ↥S → E)
  let W := F.submatrix (Subtype.val : ↥S → E) id
  have eq : mat A S = R * (U * W) := by
    rw [← Matrix.mul_assoc]
    ext i j
    change (∑ k ∈ S, A i j k) = ∑ k : ↥S, A i j k
    exact (Finset.sum_coe_sort S (A i j)).symm
  have one : Function.Injective (mat A S).mulVec := Matrix.mulVec_injective_of_det_ne_zero ne
  rw [eq] at one
  have wi : Function.Injective W.mulVec := by
    intro x y h
    apply one
    simp only [← Matrix.mulVec_mulVec,h]
  have ws : Function.Surjective W.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [LinearMap.finrank_range_of_inj (show Function.Injective W.mulVecLin from wi)]
    simpa using card
  refine ⟨S,?_,wi⟩
  intro x y eq
  obtain ⟨x,rfl⟩ := ws x
  obtain ⟨y,rfl⟩ := ws y
  apply congrArg W.mulVecLin
  apply one
  change U *ᵥ (W *ᵥ x) = U *ᵥ (W *ᵥ y) at eq
  simp only [← Matrix.mulVec_mulVec,eq]

end
end Harborth.Splitting.Select
end

/-! ### Minor -/
section
namespace Harborth.Splitting.Trace
open Harborth.Lists.OrderOne.Shift Module Polynomial Matrix Finset
noncomputable section
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
set_option maxHeartbeats 1800000

theorem minor (A : Matrix J I K) :
    ∃ (r : ℕ) (rows : Fin r → J) (cols : Fin r → I), Function.Injective rows ∧
      Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0 ∧
      ∃ Z : Matrix (Fin r) I K, A.submatrix id cols * Z = A := by
  classical
  obtain ⟨ι,c,ic,span,li⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c ic
  let e := (Fintype.equivFin ι).symm
  let cols := c ∘ e
  let B := A.submatrix id cols
  have ib : Function.Injective B.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    exact li.comp e e.injective
  have eq : LinearMap.range B.mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,← span]
    have h : B.col = (A.col ∘ c) ∘ e := rfl
    rw [h,EquivLike.range_comp]
  have span' (i) : ∃ v, B *ᵥ v = A.col i := by
    change A.col i ∈ LinearMap.range B.mulVecLin
    rw [eq,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose z hz using span'
  let Z := Matrix.of fun j i => z i j
  have bz : B * Z = A := by ext j i; exact congrFun (hz i) j
  obtain ⟨R,h⟩ := Select.left B ib
  obtain ⟨S,ir,is⟩ := Select.choose_cells R B (by rw [h];simp [Function.Injective])
  have lo := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (B.submatrix (Subtype.val : ↥S → J) id).mulVecLin from is)
  have hi := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (R.submatrix id (Subtype.val : ↥S → J)).mulVecLin from ir)
  have card : Fintype.card (Fin (Fintype.card ι)) = Fintype.card ↥S := by
    simpa only [Module.finrank_pi] using le_antisymm lo hi
  let u := Fintype.equivOfCardEq card
  let rows := (Subtype.val : ↥S → J) ∘ u
  refine ⟨_,rows,cols,Subtype.val_injective.comp u.injective,ic.comp e.injective,?_,Z,bz⟩
  have inj : Function.Injective (A.submatrix rows cols).mulVec := by
    intro x y eq
    apply is
    funext j
    obtain ⟨k,rfl⟩ := u.surjective j
    exact congrFun eq k
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero

end
end Harborth.Splitting.Trace
end

/-! ### Generic -/
section
namespace Harborth.Splitting.Trace
open Harborth.Lists.OrderOne.Shift Matrix Module LinearMap
noncomputable section
variable {K F H I J : Type} [Field K] [Field F] [Fintype I] [Fintype J] [Fintype H]
set_option maxHeartbeats 1800000

lemma full_rank {r : ℕ} (A : Matrix J I K) (u : Fin r → J) (v : Fin r → I)
    (det : (A.submatrix u v).det ≠ 0) (Z : Matrix (Fin r) I K) (eq : A.submatrix _root_.id v * Z = A) :
    A.rank = r := by
  apply le_antisymm
  · exact (congrArg Matrix.rank eq.symm).le.trans ((rank_mul_le_left _ _).trans
      ((rank_le_card_width _).trans (Fintype.card_fin r).le))
  have h := rank_submatrix_le A u v
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)),
    Fintype.card_fin] at h
  exact h

end
end Harborth.Splitting.Trace
end

/-! ### Specialization -/
section
namespace Harborth.Splitting.Marked
open Matrix Module LinearMap
noncomputable section
variable {K F A I E : Type} [Field K] [Field F] [CommRing A] [Fintype I] [Fintype E]
set_option maxHeartbeats 1800000

theorem specialize (φ : A →+* K) (hf : Function.Injective φ) (ψ : A →+* F)
    (M : Matrix E I A) : (M.map ψ).rank ≤ (M.map φ).rank := by
  obtain ⟨r,u,v,_,_,nz,Z,h⟩ := Trace.minor (M.map ψ)
  rw [Trace.full_rank _ _ _ nz Z h]
  have ne : (φ.mapMatrix (M.submatrix u v)).det ≠ 0 := by
    rw [← RingHom.map_det]
    apply (map_ne_zero_iff _ hf).mpr
    intro z
    apply nz
    change (ψ.mapMatrix (M.submatrix u v)).det = 0
    rw [← RingHom.map_det,z,map_zero]
  have le := rank_submatrix_le (M.map φ) u v
  have det : ((M.map φ).submatrix u v).det ≠ 0 := ne
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)),
    Fintype.card_fin] at le
  exact le

end
end Harborth.Splitting.Marked
end
