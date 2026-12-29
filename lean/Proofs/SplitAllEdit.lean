import SplitAllMoments
import OddTwoStarCount

namespace Harborth.SplitAll
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n N a b p α : ℕ}
variable {x : Fin n → K} {y : Fin N → K} {Q : K → K → K → K}

def before (B : Fin N → Bool) (z : Fin N) :=
  univ.filter fun u => B u = B z ∧ u < z

def early (B : Fin N → Bool) (v : Bool) (α : ℕ) :=
  univ.filter fun z => B z ≠ v ∧ (before B z).card ≤ α

lemma early_card (B : Fin N → Bool) (v : Bool) (α : ℕ) :
    (early B v α).card ≤ α+1 := by
  by_cases h : (early B v α).Nonempty
  · let z := (early B v α).max' h
    obtain ⟨_,hv,he⟩ := mem_filter.mp (show z ∈ early B v α from max'_mem _ h)
    have sub : early B v α ⊆ insert z (before B z) := by
      intro u hu
      have le : u ≤ z := le_max' _ _ hu
      rcases le.eq_or_lt with e|e
      · exact mem_insert.mpr (.inl e)
      have ne := (mem_filter.mp hu).2.1
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,by
        cases hv' : B z <;> cases hu' : B u <;> cases v <;> simp_all, e⟩))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  simp [not_nonempty_iff_eq_empty.mp h]

lemma minority (B : Fin N → Bool) : ∃ v, 2*(colour B v).card ≤ N := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun z => B z = true)
  simp only [Bool.not_eq_true,card_univ,Fintype.card_fin] at h
  unfold colour
  by_cases e : 2*#{z | B z = true} ≤ N
  · exact ⟨true,e⟩
  exact ⟨false,by omega⟩

def edit (K : Type) [Field K] (B : Fin N → Bool) (C : Fin n → Bool)
    (c : Fin N) (E : Finset (Fin N)) (z : Fin N) (i j : Fin n) :=
  entry K B C c z i j + if z ∈ E then triangle K C i j else 0

lemma edit_pattern (B B' : Fin N → Bool) (C : Fin n → Bool) (c : Fin N) :
    Pattern (edit K B C c (univ.filter fun z => B z ≠ B' z)) B' C (B c) := by
  intro z
  obtain ⟨σ,θ,h⟩ := entry_clean (K:=K) B C c z
  refine ⟨σ,θ,fun i j ne => ?_⟩
  rw [edit,h i j ne,add_right_comm,add_right_comm _ (σ i)]
  simp only [mem_filter,mem_univ,true_and]
  cases B c <;> cases B z <;> cases B' z <;> simp [CharTwo.add_self_eq_zero]

theorem edits (B : Fin N → Bool) (C : Fin n → Bool) (c : Fin N)
    (quota : 2*(p+1) ≤ N) (cap : α+p+2 ≤ N) :
    ∃ E : Finset (Fin N), (∀ z ∈ E, α < (before B z).card) ∧
      ∀ {x : Fin n → K} {y : Fin N → K} {Q : K → K → K → K},
      Function.Injective x → Function.Injective y → a+b+3 = n → Box a p b Q →
      (∀ u, Rep a b (fun s w => Q s u w)) → Tests x y a b p (edit K B C c E) Q → Q = 0 := by
  obtain ⟨v,hv⟩ := minority B
  have sub : colour B v ⊆ (early B v α)ᶜ := by
    intro z hz
    simp [early,(mem_filter.mp hz).2]
  have count : max (colour B v).card (p+1) ≤ (early B v α)ᶜ.card := by
    apply max_le (card_le_card sub)
    rw [card_compl,Fintype.card_fin]
    have := early_card B v α
    omega
  obtain ⟨T,ht,hT,sz⟩ := exists_subsuperset_card_eq sub (le_max_left _ _) count
  let B' := fun z => if z ∈ T then v else !v
  have eq : colour B' v = T := by ext z; by_cases h : z ∈ T <;> simp [colour,B',h]
  refine ⟨univ.filter (fun z => B z ≠ B' z),?_,?_⟩
  · intro z hz
    have ne := (mem_filter.mp hz).2
    by_contra! e
    by_cases h : B z = v
    · have hz' := ht (show z ∈ colour B v by simp [colour,h])
      exact ne (by simp [B',hz',h])
    have off : z ∉ T := fun m => (mem_compl.mp (hT m)) (by simp [early,h,e])
    exact ne (by cases v <;> simp_all [B'])
  intro x y Q hx hy size box rep tests
  apply clear_strip hy (S:=colour B' v) box.middle
  · exact class_roots hx hy size box rep B' C (B c) (edit_pattern B B' C c) tests v
      (by rw [eq,sz]; omega)
  rw [eq,sz]; omega

#print axioms edits
end
end Harborth.SplitAll
