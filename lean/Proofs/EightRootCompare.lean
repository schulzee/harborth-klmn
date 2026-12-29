import EightRootSource
import EightLocal
import EightAgreementRank

namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {u : Ix → K} {M N : Mask} {i k : Ix}
set_option maxHeartbeats 1400000

theorem zero_gauge (ind : AlgebraicIndependent (ZMod 2) u) (h : A u M = 0) :
    Gauge M ∅ ∅ := by
  have zero : A u M ![1,0] = 0 := by rw [h]; rfl
  have nz : (![1,0] : Fin 2 → K) ≠ 0 := fun z => one_ne_zero (congrFun z 0)
  rcases local_root u ind (fun _ : Unit => M) ∅ (by simp) _ nz
    (fun _ => (A_zero ind.injective _ _).mp zero) with ⟨j,e,_⟩|⟨j,g⟩
  · simp at e
  by_contra ne
  exact target_nonzero ind (g ()) ne zero

lemma source_kernel (ind : AlgebraicIndependent (ZMod 2) u) (ne : A u M ≠ 0)
    (g : Gauge M {i} ∅) (Q : Fin 2 → K) :
    A u M Q = 0 ↔ Q 0 + u i * Q 1 = 0 := by
  constructor
  · intro z
    rcases kernel_root u ind M ∅ (by simp) Q ((A_zero ind.injective _ _).mp z) i g with e|e
    · exact e
    exact False.elim (ne (LinearMap.ext fun R => (A_zero ind.injective _ _).mpr
      (gauge_kernel ind.injective e R)))
  intro z
  obtain ⟨f,_,eq,_⟩ := source_normal ind.injective g Q i
  have e : rowList u i (entry u Q i) f = 0 := by funext j; simp [rowList,entry,z]
  rw [eq,e,map_zero]

lemma singleton_or_row (ind : AlgebraicIndependent (ZMod 2) u)
    (h : ∃ Q ≠ 0, A u M Q = 0) :
    (∃ i, Gauge M {i} ∅) ∨ ∃ j, Gauge M ∅ {j} := by
  obtain ⟨Q,nz,hQ⟩ := h
  rcases local_array u ind (fun _ : Unit => M) ∅ (by simp) _ nz
    (fun _ => (A_zero ind.injective _ _).mp hQ) with ⟨j,g⟩|⟨j,g⟩
  · exact .inl ⟨j,g ()⟩
  · exact .inr ⟨j,g ()⟩

omit [Algebra (ZMod 2) K] [CharP K 2] in
lemma other_root (rg : LinearMap.range (A u M) = LinearMap.range (A u N))
    (nz : ∃ q ≠ 0, A u M q = 0) : ∃ q ≠ 0, A u N q = 0 := by
  have le := rank_le nz
  rw [rg] at le
  have b := (A u N).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at b
  by_contra! h
  have z : LinearMap.ker (A u N) = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun q eq => Classical.byContradiction fun n => h q n eq
  rw [z,finrank_bot] at b
  omega

omit [Algebra (ZMod 2) K] in
lemma mass_common (hu : Function.Injective u)
    (g : Gauge M ∅ {i}) (h : Gauge N ∅ {k}) (Q R : Fin 2 → K)
    (ne : A u M Q ≠ 0) (eq : A u M Q = A u N R) : i = k := by
  obtain ⟨x,e⟩ := target_span hu g Q
  obtain ⟨y,f⟩ := target_span hu h R
  have xn : x ≠ 0 := by intro z; rw [z,zero_smul] at e; exact ne e
  have z := congrFun (e.symm.trans (eq.trans f)) 0
  have t := congrFun (e.symm.trans (eq.trans f)) 1
  simp only [Pi.smul_apply,smul_eq_mul,point_apply,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at z t
  apply hu
  apply mul_left_cancel₀ (mul_ne_zero xn (lagrangeWeight_ne_zero hu i))
  linear_combination t - u k * z

theorem common_target (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M N : Mask) (ne : A u M ≠ 0)
    (rg : LinearMap.range (A u M) = LinearMap.range (A u N))
    (ker : LinearMap.ker (A u M) ≠ LinearMap.ker (A u N))
    (nz : ∃ q ≠ 0, A u M q = 0) :
    ∃ j, Gauge M ∅ {j} ∧ Gauge N ∅ {j} ∧ ∀ j', Gauge M ∅ {j'} → j = j' := by
  obtain ⟨Q,nQ⟩ := nonzero_vec ne
  have mem : A u M Q ∈ LinearMap.range (A u N) := by rw [← rg]; exact ⟨Q,rfl⟩
  obtain ⟨R,e⟩ := mem
  have nn : A u N ≠ 0 := fun z => nQ (by rw [← e,z]; rfl)
  suffices ∃ j, Gauge M ∅ {j} ∧ Gauge N ∅ {j} by
    obtain ⟨j,p,q⟩ := this
    exact ⟨j,p,q,fun _ => target_unique ind.injective ne p⟩
  rcases singleton_or_row ind nz with ⟨i,p⟩|⟨i,p⟩ <;>
    rcases singleton_or_row ind (other_root rg nz) with ⟨k,q⟩|⟨k,q⟩
  · have ik : i ≠ k := by
      rintro rfl
      apply ker
      ext v
      rw [LinearMap.mem_ker,LinearMap.mem_ker,source_kernel ind ne p,source_kernel ind nn q]
    exact two_sources ind.injective p q ik Q R nQ e.symm
  · exact ⟨k,source_point ind.injective p Q nQ (e.symm ▸ target_span ind.injective q R),q⟩
  · exact ⟨i,p,source_point ind.injective q R (e.symm ▸ nQ) (e ▸ target_span ind.injective p Q)⟩
  · obtain rfl := mass_common ind.injective p q Q R nQ e.symm
    exact ⟨i,p,q⟩

#print axioms zero_gauge
#print axioms common_target
end
end Harborth.EvenStage.Eight
