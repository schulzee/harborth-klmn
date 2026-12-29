import EightAcross

/-! The full stacked-difference rule and vector proportionality rule
for arbitrary finite lists in Section 8. -/
namespace Harborth.EvenStage.Eight
open scoped Classical
noncomputable section
variable {K I X Y : Type} [Field K] [Infinite K] [Fintype X] [Fintype Y] {n : ℕ}
    (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (T : I → (X → K) →ₗ[K] (Y → K)) (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (P : Fin n → X → K) (hp : P ≠ 0) (L : Fin n → Y → K) (S : Finset I)
    (eq : ∀ a ∈ S, T a (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i)

omit [Infinite K] [Fintype X] [Fintype Y] in
include eq in
theorem fixed_map (g : (X → K) →ₗ[K] (Y → K)) (hi : Function.Injective s)
    (size : n ≤ (S.filter fun a => g = T a).card) : ∀ i, g (P i) = L i := by
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let A := S.filter fun a => g = T a
  let e : Fin n ↪ I := (Fin.castLEEmb size).trans (A.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin n) : e i ∈ A := A.orderEmbOfFin_mem rfl _
  intro i
  funext j
  have ev : Matrix.mulVec (Matrix.vandermonde (s ∘ e)) (fun r => g (P r) j) =
      Matrix.mulVec (Matrix.vandermonde (s ∘ e)) (fun r => L r j) := by
    funext k
    obtain ⟨ha,hg⟩ := Finset.mem_filter.mp (he k)
    rw [hg]
    simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,Function.comp_apply,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (eq _ ha) j
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hi.comp e.injective)) ev) i

include hs ht hp eq in
theorem common_map (size : 2*n ≤ S.card)
    (sep : ∀ a ∈ S, ∀ b ∈ S, T a ≠ T b → ∀ v, T a v = T b v → v = 0) :
    ∃ a ∈ S, S.card < (S.filter fun b => T a = T b).card + n ∧ ∀ i, T a (P i) = L i := by
  have large : ∃ a ∈ S, S.card < (S.filter fun b => T a = T b).card + n := by
    by_contra! h
    obtain ⟨B,sub,dis,good⟩ := unlike_full S size T (fun a ha => by have := h a ha; omega)
    apply no_stacks F s hs T ht P hp L S eq B sub dis
    · exact fun i => (good i).imp fun _ ha => ha.1
    intro i v hv
    obtain ⟨a,ha,b,hb,hne⟩ := good i
    exact sep a (sub i ha) b (sub i hb) hne v (hv a ha b hb)
  obtain ⟨a,ha,h⟩ := large
  exact ⟨a,ha,h,fixed_map s T P L S eq (T a) hs.injective (by omega)⟩

include hs in
theorem proportional (w : I → Y → K) (hw : ∀ a j, w a j ∈ F)
    (u : Fin n → K) (hu : u ≠ 0) (size : 2*n ≤ S.card)
    (h : ∀ a ∈ S, (∑ i, s a ^ i.val * u i) • w a = ∑ i, s a ^ i.val • L i) :
    ∃ a ∈ S, S.card < (S.filter fun b => w a = w b).card + n ∧ ∀ i, u i • w a = L i := by
  let A (a) : (Unit → K) →ₗ[K] (Y → K) :=
    { toFun := fun v => v () • w a
      map_add' := by simp [add_smul]
      map_smul' := by simp [mul_smul] }
  have ha : ∀ a v, (∀ i, v i ∈ F) → ∀ j, A a v j ∈ F :=
    fun a v hv j => F.mul_mem (hv ()) (hw a j)
  have ne : (fun i (_ : Unit) => u i) ≠ 0 := fun e => hu (funext fun i => congrFun (congrFun e i) ())
  have eq' (a) (ha : a ∈ S) :
      A a (∑ i, s a ^ i.val • fun _ : Unit => u i) = ∑ i, s a ^ i.val • L i := by
    simpa [A,Finset.sum_smul,mul_smul] using h a ha
  have diff (a b) : A a = A b ↔ w a = w b := by
    constructor
    · intro e
      simpa [A] using DFunLike.congr_fun e (fun _ => 1)
    intro e
    ext v j
    simp [A,e]
  have sep : ∀ a ∈ S, ∀ b ∈ S, A a ≠ A b → ∀ v, A a v = A b v → v = 0 := by
    intro a _ b _ hn v e
    have z : v () • (w a - w b) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr e
    have zv := (smul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (mt (diff a b).mpr hn))
    exact funext fun _ => zv
  obtain ⟨a,ha',hsize,hit⟩ := common_map F s hs A ha _ ne L S eq' size sep
  exact ⟨a,ha',by simpa only [diff] using hsize,hit⟩

#print axioms no_stacks
#print axioms proportional
end
end Harborth.EvenStage.Eight
