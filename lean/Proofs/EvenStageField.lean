import EvenStageKeys

namespace Harborth.EvenStage
open Harborth.Paper1 Module
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m n a d L : ℕ}
private theorem project_mul (φ : E →ₗ[K] K) (x : K) (y : E) :
    φ (algebraMap K E x * y) = x * φ y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Dimension descent for a homogeneous system preserved by coefficient
projections. The extension field need not have finite degree. -/
theorem descend_dim {ι : Type} [Fintype ι]
    (S : Submodule K (ι → K)) (U : Submodule E (ι → E))
    (h : ∀ v ∈ U, ∀ φ : E →ₗ[K] K, (fun i => φ (v i)) ∈ S) :
    finrank E U ≤ finrank K S := by
  classical
  let r := finrank K S
  let b := (finBasis K S).equivFun
  obtain ⟨g,hg⟩ := LinearMap.exists_extend b.toLinearMap
  let e (i : ι) : ι → K := Pi.single i 1
  let f : U →ₗ[E] (Fin r → E) :=
    { toFun := fun v j => ∑ i, (algebraMap K E (g (e i) j)) * v.val i
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext j
        simp only [SetLike.val_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have z (φ : E →ₗ[K] K) : (fun i => φ (v.val i)) = 0 := by
      let w : S := ⟨_, h v.val v.property φ⟩
      have rep : w.val = ∑ i, φ (v.val i) • e i := by
        ext i
        simp [w,e,Finset.sum_apply,Pi.single_apply]
      have bw : b w = 0 := by
        change b.toLinearMap w = 0
        rw [← hg,LinearMap.comp_apply,Submodule.subtype_apply,rep,map_sum]
        ext j
        have hj := congrArg φ (congrFun hv j)
        change φ (∑ i, algebraMap K E (g (e i) j) * v.val i) = φ 0 at hj
        simp only [map_sum,project_mul,map_zero] at hj
        simpa only [map_sum,project_mul,map_zero,mul_comm,Finset.sum_apply,map_smul,
          Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hj
      have wz := b.injective (bw.trans (map_zero b).symm)
      exact congrArg Subtype.val wz
    apply Subtype.ext
    ext i
    by_contra ne
    obtain ⟨φ,_,he⟩ := LinearMap.exists_extend_of_notMem
      (p := (⊥ : Submodule K E)) (v := v.val i) (0 : (⊥ : Submodule K E) →ₗ[K] K)
      (by simpa using ne) 1
    exact one_ne_zero (he.symm.trans (congrFun (z φ) i))
  simpa [r] using LinearMap.finrank_le_finrank_of_injective inj

namespace Data
variable (D : Data K m n)
def extend (E : Type) [Field E] [Algebra K E] : Data E m n where
  x := algebraMap K E ∘ D.x
  u := algebraMap K E ∘ D.u
  hx := (algebraMap K E).injective.comp D.hx
  hu := (algebraMap K E).injective.comp D.hu
  bit := D.bit
  lift p i q j := algebraMap K E (D.lift p i q j)

private lemma proj_eval (φ : E →ₗ[K] K) (J : Coeff E a d L) (u s v y : K) :
    φ (eval J (algebraMap K E u) (algebraMap K E s)
      (algebraMap K E v) (algebraMap K E y)) = eval (fun t => φ (J t)) u s v y := by
  rw [eval,map_sum,eval]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm, mul_comm (φ (J t)),← project_mul]
  simp [alt,term]

private lemma wt (x : Fin m → K) (i : Fin m) :
    lagrangeWeight (algebraMap K E ∘ x) i = algebraMap K E (lagrangeWeight x i) := by
  simp [lagrangeWeight]

private lemma proj_strip (φ : E →ₗ[K] K) (J : Coeff E a d L) (r t : ℕ) (p q : Fin m) :
    φ ((D.extend E).strip J r t p q) = D.strip (fun i => φ (J i)) r t p q := by
  simp only [strip,extend,Function.comp_apply,wt,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← proj_eval,← project_mul]
  simp only [map_mul,map_sub,map_pow]

theorem proj_key (φ : E →ₗ[K] K) (J : Coeff E a d L) (r t k l : ℕ) :
    φ ((D.extend E).key J r t k l) = D.key (fun i => φ (J i)) r t k l := by
  simp only [key,moment,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← proj_strip,← project_mul]
  simp only [extend,Function.comp_apply,wt,map_mul,map_pow]

theorem extend_dim (E : Type) [Field E] [Algebra K E] (a d L b : ℕ) :
    finrank E ((D.extend E).space a d L b) ≤ finrank K (D.space a d L b) := by
  apply descend_dim
  rintro J ⟨cross,keys⟩ φ
  constructor
  · intro p i q j hp hi bit
    rw [← proj_eval]
    exact (congrArg φ (cross p i q j hp hi bit)).trans (map_zero φ)
  · intro c hc r t k l hr ht hk hl
    rw [← proj_key,keys c hc r t k l hr ht hk hl,map_zero]

/-- #202, Corollary D, with a separate rational function field for
the nodes of the subgraph. The compatibility equality expresses the
choice of paths to the surviving vertices inside this subgraph. -/
theorem corollaryD_ext (T : Data E (2*a+1) (2*d)) (p : Fin (2*a+1)) (L : ℕ)
    (S : Data K (2*a) (2*d)) (compat : T.remove p = S.extend E) :
    finrank E (T.space a d L 1) ≤ finrank K (S.space a d L 0) := by
  have h := corollaryD T p L
  rw [compat] at h
  exact h.trans (S.extend_dim E a d L 0)

#print axioms descend_dim
#print axioms proj_key
#print axioms corollaryD_ext
end Data
end
end Harborth.EvenStage
