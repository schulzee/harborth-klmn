import EightAcross
import ParallelSmallOddSeries

/-! Factor a family of differences with a common kernel through one
linear functional. Its values need not lie in the column subfield. -/
namespace Harborth.EvenStage.Nine.Affine
open Harborth.EvenStage.Eight
noncomputable section
variable {K I Y : Type} [Field K]

lemma common_factor (F : Subfield K) (T : I → (Fin 2 → K) →ₗ[K] (Y → K))
    (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (r : I) (v : Fin 2 → K) (ne : v ≠ 0) :
    ∃ (f : (Fin 2 → K) →ₗ[K] K) (w : I → Y → K), (∀ a j, w a j ∈ F) ∧
      ∀ a, T a v = T r v → ∀ p, T a p - T r p = f p • w a := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  change v k ≠ 0 at hk
  let l : Fin 2 := if k = 0 then 1 else 0
  have neq : k ≠ l := by unfold l; split <;> omega
  let e : Fin 2 → K := Pi.single l 1
  have he : ∀ i, e i ∈ F := by intro i; simp only [e,Pi.single_apply]; split <;> simp
  let f : (Fin 2 → K) →ₗ[K] K :=
    LinearMap.proj l - (v l / v k) • LinearMap.proj k
  refine ⟨f,fun a => T a e - T r e,fun a j => F.sub_mem (ht a _ he j) (ht r _ he j),?_⟩
  intro a hv p
  have decomp : p = (p k / v k) • v + f p • e := by
    funext i
    simp only [f,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,Pi.single_apply]
    rcases show i = k ∨ i = l by omega with rfl|rfl
    · rw [if_neg neq]; field_simp; ring
    rw [if_pos rfl]; field_simp; ring
  conv_lhs => rw [decomp]
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,hv,add_sub_add_left_eq_sub,smul_sub]

def graphMap (w : Y → K) : (Option Y → K) →ₗ[K] (Y → K) where
  toFun z j := z (some j) - z none * w j
  map_add' := by intro x y; funext j; simp; ring
  map_smul' := by intro c x; funext j; simp; ring

lemma graph_joint (w z : Y → K) (ne : w ≠ z) (p : Option Y → K)
    (hw : graphMap w p = 0) (hz : graphMap z p = 0) : p = 0 := by
  have e (j) : p (some j) = p none * w j := sub_eq_zero.mp (congrFun hw j)
  have n : p none = 0 := by
    by_contra nz
    apply ne
    funext j
    exact mul_left_cancel₀ nz ((e j).symm.trans (sub_eq_zero.mp (congrFun hz j)))
  funext i
  cases i with
  | none => exact n
  | some j => rw [e,n,zero_mul]; rfl

open Finset Harborth.ParallelSmallOdd
open scoped Classical

variable [Infinite K] [Fintype Y] {n : ℕ}

theorem common_kernel (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (T : I → (Fin 2 → K) →ₗ[K] (Y → K)) (ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F)
    (P : Fin n → Fin 2 → K) (L : Fin n → Y → K)
    (eq : ∀ a, T a (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i)
    (S : Finset I) (hS : 2*n ≤ S.card) (r : I) (hr : r ∈ S)
    (v : Fin 2 → K) (ne : v ≠ 0) (com : ∀ a ∈ S, T a v = T r v) :
    ∃ b : I, ∀ a, T b (∑ i, s a ^ i.val • P i) = ∑ i, s a ^ i.val • L i := by
  obtain ⟨f,w,hw,hf⟩ := common_factor F T ht r v ne
  let R (i : Fin n) : Option Y → K := fun j => Option.elim j (f (P i)) (L i - T r (P i))
  let A (a : I) := graphMap (w a)
  have coeff (a : I) (ha : a ∈ S) (i : Fin n) : A a (R i) = L i - T a (P i) := by
    change L i - T r (P i) - f (P i) • w a = _
    rw [← hf a (com a ha)]; abel
  have val (a : I) (ha : a ∈ S) : A a (∑ i, s a ^ i.val • R i) = 0 := by
    simp only [map_sum,map_smul,coeff a ha,smul_sub,sum_sub_distrib]
    apply sub_eq_zero.mpr; simpa only [map_sum,map_smul] using (eq a).symm
  have field (a : I) (z : Option Y → K) (hz : ∀ i, z i ∈ F) (j) : A a z j ∈ F :=
    F.sub_mem (hz _) (F.mul_mem (hz _) (hw _ _))
  suffices ∃ b ∈ S, ∀ i, A b (R i) = 0 by
    obtain ⟨b,hb,zero⟩ := this
    have e (i) : T b (P i) = L i := (sub_eq_zero.mp ((coeff b hb i).symm.trans (zero i))).symm
    exact ⟨b,fun a => by simp only [map_sum,map_smul,e]⟩
  by_cases h : R = 0
  · exact ⟨r,hr,fun i => by simp [h]⟩
  obtain ⟨b,hb,num⟩ := heavy F s hs A field R h S hS val w
    (fun a _ b _ h => graph_joint _ _ h)
  let U := @Finset.filter I (fun j => w b = w j) (fun _ => Classical.propDecidable _) S
  let e := (Fintype.equivFin U).symm
  have inz := hs.injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨b,hb,series_inj inz (by simpa [U] using num : n ≤ Fintype.card U)
    (c:=fun i => A b (R i)) ?_⟩
  intro j
  obtain ⟨hj,he⟩ := (@Finset.mem_filter I (fun j => w b = w j) (fun _ => Classical.propDecidable _) _ _).mp (e j).property
  have t := val (e j).val hj
  simpa only [series,map_sum,map_smul,A,he,Function.comp_apply] using t

#print axioms common_kernel
end
end Harborth.EvenStage.Nine.Affine
