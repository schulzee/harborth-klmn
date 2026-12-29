import SplitAllProjection
/-! Card 142 §5. Specialization of a subspace by polynomial representatives.
Eliminate one coordinate at a time, without a choice of maximal minors. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap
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

#print axioms rank_red
end
end Harborth.SplitAll.Trace
