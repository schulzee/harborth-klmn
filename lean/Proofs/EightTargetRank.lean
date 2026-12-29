import EightTarget
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K}
set_option maxHeartbeats 1400000

def point (u : Ix → K) (j : Ix) : Fin 6 → K := coord u (Pi.single j 1)

omit [CharP K 2] in
lemma point_apply (u : Ix → K) (j : Ix) (t : Fin 6) :
    point u j t = lagrangeWeight u j * u j^t.val := by
  simp [point,coord,Pi.single_apply]

omit [CharP K 2] in
lemma point_ne (hu : Function.Injective u) (j : Ix) : point u j ≠ 0 := by
  intro h
  have p := congrFun h 0
  simp [point_apply,lagrangeWeight_ne_zero hu] at p

lemma target_repr (hu : Function.Injective u) {M : Mask} {j : Ix}
    {a b : Ix → Bool}
    (g : ∀ i k, i ≠ k → i ∉ (∅ : Finset Ix) → k ∉ ({j} : Finset Ix) → M i k = (a i ^^ b k))
    (Q : Fin 2 → K) : A u M Q = raw u (residual M a b) Q j • point u j := by
  let R := residual M a b
  have eq : A u R Q = A u M Q := by
    obtain ⟨x,y,e⟩ := raw_residual hu M a b Q
    exact (A_eq hu R M Q Q).mpr ⟨x,y,fun k => by dsimp [R]; rw [e]; ring⟩
  rw [← eq]
  have r : raw u R Q = raw u R Q j • (Pi.single j 1 : Ix → K) := by
    funext k
    by_cases kj : k = j
    · simp [kj]
    rw [Pi.smul_apply,Pi.single_eq_of_ne kj,smul_zero]
    unfold raw
    apply sum_eq_zero
    intro i _
    by_cases ik : i = k
    · subst i; simp [CharTwo.add_self_eq_zero]
    simp [R,residual,g i k ik (notMem_empty _) (by simpa using kj)]
  change coord u (raw u R Q) = raw u R Q j • coord u (Pi.single j 1)
  exact (congrArg (coord u) r).trans (map_smul _ _ _)

lemma target_span (hu : Function.Injective u) {M : Mask} {j : Ix} (g : Gauge M ∅ {j})
    (Q : Fin 2 → K) : ∃ c : K, A u M Q = c • point u j := by
  obtain ⟨a,b,e⟩ := g
  exact ⟨_,target_repr hu e Q⟩

lemma fix_col {M : Mask} {j : Ix} {a b : Ix → Bool}
    (g : ∀ i k, i ≠ k → i ∉ (∅ : Finset Ix) → k ∉ ({j} : Finset Ix) → M i k = (a i ^^ b k))
    (z : Bool) (eq : ∀ i, i ≠ j → residual M a b i j = z) : Gauge M ∅ ∅ := by
  refine ⟨a,fun k => if k = j then b j ^^ z else b k,?_⟩
  intro i k ik _ _
  dsimp only
  by_cases kj : k = j
  · subst k
    rw [if_pos rfl,← eq i ik]
    unfold residual
    generalize M i j = r
    cases r <;> cases a i <;> cases b j <;> rfl
  rw [if_neg kj]
  exact g i k ik (notMem_empty _) (by simpa using kj)

theorem target_nonzero [Algebra (ZMod 2) K] (ind : AlgebraicIndependent (ZMod 2) u)
    {M : Mask} {j : Ix} (g : Gauge M ∅ {j}) (ne : ¬ Gauge M ∅ ∅) :
    A u M ![1,0] ≠ 0 := by
  obtain ⟨a,b,e⟩ := g
  rw [target_repr ind.injective e]
  have exists_bit (z : Bool) : ∃ i, i ≠ j ∧ residual M a b i j = z := by
    by_contra! h
    apply ne
    refine fix_col e (!z) fun i ij => ?_
    specialize h i ij
    cases u' : residual M a b i j <;> cases z <;> simp_all
  obtain ⟨i,ij,p⟩ := exists_bit true
  obtain ⟨k,kj,q⟩ := exists_bit false
  exact smul_ne_zero (target_ne ind _ _ _ _ ij kj p q) (point_ne ind.injective j)

omit [CharP K 2] in
lemma nonzero_vec {M : Mask} (ne : A u M ≠ 0) : ∃ Q, A u M Q ≠ 0 := by
  by_contra! h
  exact ne (LinearMap.ext h)

theorem rank_target (hu : Function.Injective u) {M : Mask} {j : Ix} (g : Gauge M ∅ {j})
    (ne : A u M ≠ 0) : LinearMap.range (A u M) = Submodule.span K {point u j} := by
  apply le_antisymm
  · rintro _ ⟨Q,rfl⟩
    exact Submodule.mem_span_singleton.mpr (by
      obtain ⟨x,hx⟩ := target_span hu g Q
      exact ⟨x,hx.symm⟩)
  obtain ⟨Q,nz⟩ := nonzero_vec ne
  obtain ⟨c,e⟩ := target_span hu g Q
  have cn : c ≠ 0 := by intro z; rw [z,zero_smul] at e; exact nz e
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact ⟨c⁻¹ • Q,by rw [map_smul,e,inv_smul_smul₀ cn]⟩

theorem target_unique (hu : Function.Injective u) {M : Mask} (ne : A u M ≠ 0)
    {j k : Ix} (g : Gauge M ∅ {j}) (h : Gauge M ∅ {k}) : j = k := by
  obtain ⟨Q,nz⟩ := nonzero_vec ne
  obtain ⟨x,e⟩ := target_span hu g Q
  obtain ⟨y,f⟩ := target_span hu h Q
  have xn : x ≠ 0 := by intro z; rw [z,zero_smul] at e; exact nz e
  have z := congrFun (e.symm.trans f) 0
  have t := congrFun (e.symm.trans f) 1
  simp only [Pi.smul_apply,smul_eq_mul,point_apply,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at z t
  apply hu
  apply mul_left_cancel₀ (mul_ne_zero xn (lagrangeWeight_ne_zero hu j))
  linear_combination t - u k * z

#print axioms target_nonzero
#print axioms rank_target
#print axioms target_unique
end
end Harborth.EvenStage.Eight
