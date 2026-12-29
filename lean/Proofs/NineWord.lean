import NineWordCount
import NineWordFork
namespace Harborth.EvenStage.Nine
open Finset Words
theorem trichotomy (W : Fin 10 → Word) (S : Finset (Fin 10))
    (size : S.card = 6 ∨ S.card = 8 ∨ S.card = 10)
    (dist : ∀ a ∈ S, ∀ b ∈ S, (differ (W a) (W b)).card ≤ 2) :
    (∃ Z : Word, ∀ a ∈ S, (differ (W a) Z).card ≤ 1) ∨
    (∃ Z : Word, ∃ U : Finset Ix, U.card ≤ 2 ∧ ∀ a ∈ S, differ (W a) Z ⊆ U) ∨
    (∃ a ∈ S, 3 ≤ (S.filter fun b => W a = W b).card) ∨
    ∃ B : Fin ((S.card-4)/2) → Finset (Fin 10), (∀ i, B i ⊆ S) ∧
      (∀ i j a, a ∈ B i → a ∈ B j → i=j) ∧
      ∀ i, ∃ a ∈ B i, ∃ b ∈ B i, ∃ c ∈ B i, 3 ≤ (differ (W a) (W b) ∪ differ (W a) (W c)).card := by
  by_cases ball : ∃ Z : Word, ∀ a ∈ S, (differ (W a) Z).card ≤ 1
  · exact .inl ball
  right
  push Not at ball
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,big⟩ := ball (W a)
  have p := dist b hb a ha
  by_cases pair : ∀ c ∈ S, differ (W c) (W a) ⊆ differ (W b) (W a)
  · exact .inl ⟨_,_,p,pair⟩
  right
  push Not at pair
  obtain ⟨c,hc,bad⟩ := pair
  obtain ⟨k,ck,bk⟩ := not_subset.mp bad
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp big
  have ik : i ≠ k := by rintro rfl; exact bk hi
  have jk : j ≠ k := by rintro rfl; exact bk hj
  obtain ⟨Z,u,v,t,f⟩ := fork_of_three ij ik jk p (dist c hc a ha) (dist c hc b hb)
    (mem_differ.mp hi) (mem_differ.mp hj) (mem_differ.mp ck)
  have near (x) (hx : x ∈ S) : Near (W a) (W b) (W c) (W x) :=
    ⟨dist x hx a ha,dist x hx b hb,dist x hx c hc⟩
  obtain ⟨d,hd,far⟩ := ball Z
  have fourth := f.far (near d hd) far
  have form (x) (hx : x ∈ S) : Four (W a) (W b) (W c) (W d) (W x) :=
    classify f fourth (near x hx) (dist x hx d hd)
  have few : (S.image W).card ≤ 4 := by
    have sub : S.image W ⊆ {W a,W b,W c,W d} := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa only [mem_insert,mem_singleton,Four] using form x hx
    apply (card_le_card sub).trans
    repeat apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
    simp
  apply or_iff_not_imp_left.mpr
  intro no
  push Not at no
  obtain ⟨B,sub,dis,tr⟩ := triples W S size few (fun x hx => Nat.le_of_lt_succ (no x hx))
  refine ⟨B,sub,dis,fun r => ?_⟩
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := tr r
  exact ⟨x,hx,y,hy,z,hz,triple_dist f fourth (form x (sub r hx))
    (form y (sub r hy)) (form z (sub r hz)) xy xz yz⟩
#print axioms trichotomy
end Harborth.EvenStage.Nine
