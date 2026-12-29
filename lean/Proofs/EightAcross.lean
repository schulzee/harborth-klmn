import EightAcrossRank
import EightAcrossPairs

/-! The two second-list rules. We allow a separate linear observation at
each index and arbitrary finite dimensions for the unknowns and outputs. -/
namespace Harborth.EvenStage.Eight
open scoped Classical
noncomputable section
variable {K I X Y C : Type} [Field K] [Infinite K] [Fintype X] [Fintype Y] {n : ℕ}
    (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (T : I → (X → K) →ₗ[K] (Y → K)) (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (P : Fin n → X → K) (hp : P ≠ 0)

include hs ht hp in
theorem heavy (S : Finset I) (hS : 2*n ≤ S.card)
    (eq : ∀ a ∈ S, T a (∑ i, s a ^ i.val • P i) = 0)
    (c : I → C) (inj : ∀ a ∈ S, ∀ b ∈ S, c a ≠ c b → ∀ v, T a v = 0 → T b v = 0 → v = 0) :
    ∃ a ∈ S, n ≤ (S.filter fun b => c a = c b).card := by
  by_contra! h
  obtain ⟨B,sub,dis,good⟩ := unlike S hS c (fun a ha => (h a ha).le)
  apply no_blocks F s hs T ht P hp S eq B sub dis
  intro i v hv
  obtain ⟨a,ha,b,hb,ne⟩ := good i
  exact inj a (sub i ha) b (sub i hb) ne v (hv a ha) (hv b hb)

def augmented (T : (X → K) →ₗ[K] (Y → K)) : (X ⊕ Y → K) →ₗ[K] (Y → K) where
  toFun v := T (v ∘ Sum.inl) - (v ∘ Sum.inr)
  map_add' v w := by
    change T (v ∘ Sum.inl + w ∘ Sum.inl) - (v ∘ Sum.inr + w ∘ Sum.inr) = _
    rw [map_add]
    abel
  map_smul' k v := by
    change T (k • (v ∘ Sum.inl)) - k • (v ∘ Sum.inr) = k • _
    rw [map_smul,smul_sub]

include hs ht hp in
theorem no_stacks (L : Fin n → Y → K) (S : Finset I)
    (eq : ∀ a ∈ S, T a (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i)
    (B : Fin n → Finset I) (sub : ∀ i, B i ⊆ S)
    (dis : ∀ i j a, a ∈ B i → a ∈ B j → i = j)
    (nonempty : ∀ i, (B i).Nonempty)
    (inj : ∀ i, ∀ v, (∀ a ∈ B i, ∀ b ∈ B i, T a v = T b v) → v = 0) : False := by
  let U (a) := augmented (T a)
  let Q (i) := Sum.elim (P i) (L i)
  have hu : ∀ a v, (∀ i, v i ∈ F) → ∀ j, U a v j ∈ F :=
    fun a v hv j => F.sub_mem (ht a _ (fun x => hv (.inl x)) j) (hv (.inr j))
  have hq : Q ≠ 0 := fun h => hp (funext fun i => funext fun x => congrFun (congrFun h i) (.inl x))
  have he (a) (ha : a ∈ S) : U a (∑ i, s a ^ i.val • Q i) = 0 := by
    simp only [U,augmented,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_zero]
    convert eq a ha using 2 <;> funext j <;> simp [Function.comp_apply,Finset.sum_apply,Q]
  apply no_blocks F s hs U hu Q hq _ he B sub dis
  intro i v hv
  obtain ⟨a,ha⟩ := nonempty i
  have h' (r) (hr : r ∈ B i) : T r (v ∘ Sum.inl) = v ∘ Sum.inr := sub_eq_zero.mp (hv r hr)
  have hx := inj i _ (fun b hb c hc => (h' b hb).trans (h' c hc).symm)
  have hy := h' a ha
  rw [hx,map_zero] at hy
  funext x
  cases x with
  | inl x => exact congrFun hx x
  | inr y => exact congrFun hy.symm y

include hs ht hp in
theorem unmatched [Fintype I] (L : Fin n → Y → K)
    (eq : ∀ a, T a (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i) :
    ∃ S : Finset I, Fintype.card I ≤ S.card + 2*(n-1) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∃ v ≠ 0, T a v = T b v := by
  let R (a b : I) := ∀ v, T a v = T b v → v = 0
  rcases greedy R Finset.univ n with ⟨B,sub,dis,good⟩|⟨S,_,h,ok⟩
  · exfalso
    apply no_stacks F s hs T ht P hp L Finset.univ (fun a _ => eq a) B sub dis
    · exact fun i => (good i).imp fun _ ha => ha.1
    intro i v hv
    obtain ⟨a,ha,b,hb,hR⟩ := good i
    exact hR v (hv a ha b hb)
  · rw [Finset.card_univ] at h
    refine ⟨S,by omega,?_⟩
    intro a ha b hb
    by_contra! he
    exact ok a ha b hb (fun v eqv => by by_contra hne; exact he v hne eqv)

#print axioms heavy
#print axioms unmatched
end
end Harborth.EvenStage.Eight
