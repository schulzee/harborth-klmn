import Mathlib
namespace Harborth.EvenStage.Eight
open Finset
open scoped Classical
variable {I C : Type} {n : ℕ}

def Blocks (R : I → I → Prop) (S : Finset I) (n : ℕ) : Prop :=
  ∃ B : Fin n → Finset I, (∀ i, B i ⊆ S) ∧
    (∀ i j a, a ∈ B i → a ∈ B j → i = j) ∧
    ∀ i, ∃ a ∈ B i, ∃ b ∈ B i, R a b

lemma unlike_full (S : Finset I) (hS : 2*n ≤ S.card) (c : I → C)
    (hc : ∀ a ∈ S, (S.filter fun b => c a = c b).card ≤ S.card - n) :
    Blocks (fun a b => c a ≠ c b) S n := by
  let : LinearOrder C := linearOrderOfSTO WellOrderingRel
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let f (i : I) := toLex (c i,i)
  have hf : Function.Injective f := fun i j h => congrArg (fun p => (ofLex p).2) h
  have hm (i j) (h : f i ≤ f j) : c i ≤ c j := Prod.Lex.monotone_fst _ _ h
  let : LinearOrder I := LinearOrder.lift' f hf
  let e := S.orderEmbOfFin rfl
  have mono {i j : Fin S.card} (h : i ≤ j) : c (e i) ≤ c (e j) :=
    hm _ _ (e.monotone h)
  let a (i : Fin n) : Fin S.card := ⟨i.val, by omega⟩
  let b (i : Fin n) : Fin S.card := ⟨S.card-n+i.val, by omega⟩
  refine ⟨fun i => {e (a i),e (b i)},?_,?_,?_⟩
  · intro i x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> exact S.orderEmbOfFin_mem rfl _
  · intro i j x hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with h|h <;>
      have he := congrArg Fin.val (e.injective h) <;> simp [a,b] at he <;> omega
  intro i
  refine ⟨e (a i),by simp,e (b i),by simp,?_⟩
  intro he
  let u (j : Fin (S.card-n+1)) : Fin S.card := ⟨i.val+j.val,by omega⟩
  have hu : Function.Injective u := by
    intro j k hj
    have h := congrArg Fin.val hj
    simp [u] at h
    exact Fin.ext h
  have hl : S.card-n+1 ≤ (S.filter fun x => c (e (a i)) = c x).card := by
    rw [← Fintype.card_fin (S.card-n+1),← card_univ]
    apply card_le_card_of_injOn (fun j => e (u j))
    · intro j _
      apply mem_filter.mpr
      refine ⟨S.orderEmbOfFin_mem rfl _,le_antisymm (mono (by simp [a,u])) ?_⟩
      rw [he]
      exact mono (by simp [u,b]; omega)
    exact (e.injective.comp hu).injOn
  have hle := hc (e (a i)) (S.orderEmbOfFin_mem rfl _)
  exact (Nat.not_succ_le_self (S.card-n)) (hl.trans (by convert hle using 3; ext; simp))

lemma unlike (S : Finset I) (hS : 2*n ≤ S.card) (c : I → C)
    (hc : ∀ a ∈ S, (S.filter fun b => c a = c b).card ≤ n) :
    Blocks (fun a b => c a ≠ c b) S n :=
  unlike_full S hS c (fun a ha => (hc a ha).trans (by omega))

lemma greedy (R : I → I → Prop) (S : Finset I) (n : ℕ) :
    Blocks R S n ∨ ∃ A ⊆ S, S.card + 2 ≤ A.card + 2*n ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ R a b := by
  induction n generalizing S with
  | zero =>
    exact Or.inl ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, R a b
    · obtain ⟨a,ha,b,hb,hab⟩ := h
      let U := S \ {a,b}
      have hu : U ⊆ S := sdiff_subset
      rcases ih U with ⟨B,sub,dis,good⟩ | ⟨A,sa,ca,ok⟩
      · left
        let B' : Fin (n+1) → Finset I := Fin.cons {a,b} B
        have ne (i) (x) (hx : x ∈ B i) : x ∉ ({a,b} : Finset I) :=
          (mem_sdiff.mp (sub i hx)).2
        refine ⟨B',?_,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => simpa [B'] using (show ({a,b} : Finset I) ⊆ S from insert_subset ha (singleton_subset_iff.mpr hb))
          | succ i => simpa [B'] using Subset.trans (sub i) hu
        · intro i j x
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [B',Fin.cons_zero,Fin.cons_succ]
          · exact fun _ _ => trivial
          · exact fun hx hy => (ne _ x hy hx).elim
          · exact fun hx hy => (ne _ x hx hy).elim
          exact fun hx hy => congrArg Fin.succ (dis _ _ x hx hy)
        intro i
        cases i using Fin.cases with
        | zero => simp only [B',Fin.cons_zero]; exact ⟨a,by simp,b,by simp,hab⟩
        | succ i => simpa only [B',Fin.cons_succ] using good i
      right
      refine ⟨A,Subset.trans sa hu,?_,ok⟩
      have h1 : S.card - ({a,b} : Finset I).card ≤ U.card := le_card_sdiff _ _
      have h2 : ({a,b} : Finset I).card ≤ 2 := by
        simpa using card_insert_le a ({b} : Finset I)
      omega
    push Not at h
    exact Or.inr ⟨S,Subset.rfl,by omega,h⟩
end Harborth.EvenStage.Eight
