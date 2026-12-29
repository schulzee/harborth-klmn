import SplitAllTrace
/-! Card 142, Theorem 4. Coordinates are powers of y−x around the
collision center. Degree zero is the pair trace. All remaining projection
and survivor equations belong to the second matrix. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap
noncomputable section
variable {K I J E L : Type} [Field K] [Fintype I] [Fintype E] {q : ℕ}
set_option maxHeartbeats 1800000

def solutions (A : J → I → K[X]) : Submodule (Fr K) (I → Fr K) :=
  ker (Matrix.mulVecLin (Matrix.of fun j i => inc (A j i)))

def reduced (A : J → I → K[X]) : (I → K) →ₗ[K] J → K :=
  Matrix.mulVecLin (Matrix.of fun j i => (A j i).coeff 0)

lemma reduce_eq (A : J → I → K[X]) {x} (mem : x ∈ red (solutions A)) : reduced A x = 0 := by
  obtain ⟨f,h,e⟩ := mem
  funext j
  have z : ∑ i, A j i * f i = 0 := by
    apply inc_inj
    simp only [map_sum,map_mul,map_zero]
    exact congrFun (mem_ker.mp h) j
  have eq := congrArg (fun p : K[X] => p.coeff 0) z
  have mul0 (a b : K[X]) : (a*b).coeff 0 = a.coeff 0 * b.coeff 0 := map_mul constantCoeff a b
  simp only [finsetSum_coeff,mul0,e,coeff_zero] at eq
  exact eq

abbrev Coefs (K E : Type) (q : ℕ) := Fin q × E → K

def atCenter : Coefs K E (q+1) →ₗ[K] (E → K) where
  toFun f i := f (0,i)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def liftCenter (H : Submodule K (E → K)) : H →ₗ[K] Coefs K E (q+1) where
  toFun h z := if z.1 = 0 then h.val z.2 else 0
  map_add' := by intros;funext z;by_cases e : z.1 = 0 <;> simp [e]
  map_smul' := by intros;funext z;by_cases e : z.1 = 0 <;> simp [e]

def raise : Coefs K E q →ₗ[K] Coefs K E (q+1) where
  toFun f z := Fin.cases 0 (fun i => f (i,z.2)) z.1
  map_add' := by intros;funext ⟨i,e⟩;cases i using Fin.cases <;> simp
  map_smul' := by intros;funext ⟨i,e⟩;cases i using Fin.cases <;> simp

def split (S : Submodule K (Coefs K E (q+1))) (H : Submodule K (E → K))
    (h : ∀ z ∈ S, atCenter z ∈ H) : S →ₗ[K] H × Coefs K E q where
  toFun z := (⟨atCenter z.val,h _ z.property⟩,fun i => z.val (i.1.succ,i.2))
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

lemma split_eq (S : Submodule K (Coefs K E (q+1))) (H : Submodule K (E → K))
    (h : ∀ z ∈ S, atCenter z ∈ H) (z : S) :
    liftCenter H (split S H h z).1 + raise (split S H h z).2 = z.val := by
  funext ⟨i,e⟩
  cases i using Fin.cases <;> simp [liftCenter,raise,split,atCenter]

theorem collision (A : (J ⊕ L) → Fin (q+1) × E → K[X])
    (P : (E → K) →ₗ[K] (J → K))
    (pair : ∀ z : Coefs K E (q+1), ∀ j, reduced A z (.inl j) = P (atCenter z) j) :
    let R := reduced (fun l => A (.inr l))
    let B := R.comp (liftCenter (ker P))
    let D := R.comp raise
    finrank (Fr K) (solutions A) ≤ finrank K (ker (test B D)) + finrank K (ker D) := by
  intro R B D
  let S := red (solutions A)
  have h (z) (hz : z ∈ S) : atCenter z ∈ ker P := by
    apply mem_ker.mpr
    funext j
    rw [← pair,reduce_eq A hz];rfl
  apply bound (solutions A) B D (split S (ker P) h)
  · intro x y eq
    apply Subtype.ext
    rw [← split_eq S (ker P) h x,← split_eq S (ker P) h y,eq]
  intro z
  unfold B D
  rw [comp_apply,comp_apply,← map_add,split_eq]
  funext l
  exact congrFun (reduce_eq A z.property) (.inr l)

#print axioms collision
end
end Harborth.SplitAll.Trace
