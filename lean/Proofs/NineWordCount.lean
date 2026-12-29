import NineWordDefs

/-! K567, §8, four types (2). Enumerate each of three different
fibres separately and take one entry from each in every triple. -/
namespace Harborth.EvenStage.Nine.Words
open Finset

theorem triples (W : Fin 10 → Word) (S : Finset (Fin 10))
    (size : S.card = 6 ∨ S.card = 8 ∨ S.card = 10)
    (few : (S.image W).card ≤ 4)
    (multi : ∀ a ∈ S, (S.filter fun b => W a = W b).card ≤ 2) :
    ∃ B : Fin ((S.card-4)/2) → Finset (Fin 10), (∀ i, B i ⊆ S) ∧
      (∀ i j a, a ∈ B i → a ∈ B j → i=j) ∧
      ∀ i, ∃ a ∈ B i, ∃ b ∈ B i, ∃ c ∈ B i, W a ≠ W b ∧ W a ≠ W c ∧ W b ≠ W c := by
  let T := S.image W
  let F := fun w => S.filter fun a => W a = w
  have tot : S.card = ∑ w ∈ T, (F w).card :=
    card_eq_sum_card_fiberwise (f:=W) (fun _ h => mem_image_of_mem W h)
  have bound (U : Finset Word) (sub : U ⊆ T) : (∑ w ∈ U, (F w).card) ≤ U.card*2 := by
    calc
      _ ≤ ∑ _ ∈ U, 2 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hw)
        simpa only [F,eq_comm] using multi a ha
      _ = _ := by simp
  have large : S.card ≤ T.card*2 := tot.le.trans (bound T (Subset.refl _))
  change T.card ≤ 4 at few
  have sectionOf (w : Word) (hw : w ∈ T) :
      ∃ f : Fin ((S.card-4)/2) → Fin 10, Function.Injective f ∧ ∀ i, f i ∈ S ∧ W (f i) = w := by
    have pos : 0 < (F w).card := by
      obtain ⟨a,ha,e⟩ := mem_image.mp hw
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
    have rest := bound (T.erase w) (erase_subset _ _)
    rw [card_erase_of_mem hw] at rest
    have t := tot.trans (add_sum_erase T (fun w => (F w).card) hw).symm
    have le : (S.card-4)/2 ≤ Fintype.card (F w) := by rw [Fintype.card_coe]; omega
    let e := (Fintype.equivFin (F w)).symm
    refine ⟨fun i => (e (Fin.castLE le i)).val,
      Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective le)),?_⟩
    exact fun i => mem_filter.mp (e (Fin.castLE le i)).property
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp (show 2 < T.card by omega)
  obtain ⟨a,ia,ha⟩ := sectionOf x hx
  obtain ⟨b,ib,hb⟩ := sectionOf y hy
  obtain ⟨c,ic,hc⟩ := sectionOf z hz
  refine ⟨fun i => {a i,b i,c i},?_,?_,?_⟩
  · intro i
    simp [insert_subset_iff,(ha i).1,(hb i).1,(hc i).1]
  · intro i j t ht hu
    simp only [mem_insert,mem_singleton] at ht hu
    have ab (i j) : a i ≠ b j := fun e => xy ((ha i).2.symm.trans ((congrArg W e).trans (hb j).2))
    have ac (i j) : a i ≠ c j := fun e => xz ((ha i).2.symm.trans ((congrArg W e).trans (hc j).2))
    have bc (i j) : b i ≠ c j := fun e => yz ((hb i).2.symm.trans ((congrArg W e).trans (hc j).2))
    rcases ht with rfl|rfl|rfl <;> rcases hu with e|e|e <;>
      first | exact ia e | exact ib e | exact ic e | exact (ab _ _ e).elim |
        exact (ac _ _ e).elim | exact (bc _ _ e).elim | exact (ab _ _ e.symm).elim |
        exact (ac _ _ e.symm).elim | exact (bc _ _ e.symm).elim
  · intro i
    refine ⟨a i,by simp,b i,by simp,c i,by simp,?_⟩
    rw [(ha i).2,(hb i).2,(hc i).2]
    exact ⟨xy,xz,yz⟩

#print axioms triples
end Harborth.EvenStage.Nine.Words
