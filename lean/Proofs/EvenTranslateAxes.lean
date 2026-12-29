import EvenTranslateTop
import EvenScalarPreserveTwo
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

open Module
def flipMap : Array4 K n m →ₗ[K] Array4 K m n where
  toFun := switch
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def flipEquiv (T : Submodule K (Array4 K m n)) : T ≃ₗ[K] T.comap flipMap where
  toFun x := ⟨switch x.val,x.property⟩
  invFun x := ⟨switch x.val,x.property⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [CharP K 2] {a d : ℕ} (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (M R : Mask a d) (φ : K →+* Fr K)

set_option maxHeartbeats 900000 in
lemma rank_col (hx : ∀ i, φ (D.x i) = base (D.x i))
    (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (step : ∀ (i j : I (d+1)) (k l : I (a+1)),
      SliceHit K i.val (fun f => ∃ p q : I (d+1), p.val = f ∧ j.val ≤ q.val ∧ M p q k l) →
        R i j k l) :
    finrank K (stage D b c M) ≤ finrank K (stage D b c R) := by
  apply rank_action φ
  intro τ _ B hB w P eqn N bd
  change ∀ t, Fits D b c M (B t) at hB
  refine ⟨fun i j k l nz => step i j k l (combined_mask eqn M (fun t => (hB t).1) bd nz),
    extract_alt (action_alt (combined_alt eqn (fun t => (hB t).2.1))) N,?_⟩
  apply preserve_two (F := fun t u s v y => val (B t) u v s y) (fun t => (hB t).2.2)
    φ 0 (inc X) (by simp [hx]) hu
    (fun i => Lifted (action P) (D.u i.2.1) (D.u i.2.2.2) (D.x i.1) (D.x i.2.2.1)) N w
  · exact fun _ => extract_val _ _ _ _ _ _
  · exact fun _ => combined_val eqn _ _ _ _ (hu _) (hu _) (hx _) (hx _)

set_option maxHeartbeats 900000 in
lemma rank_row (hx : ∀ i, φ (D.x i) = base (D.x i) + inc X)
    (hu : ∀ i, φ (D.u i) = base (D.u i))
    (step : ∀ (i j : I (d+1)) (k l : I (a+1)),
      SliceHit K k.val (fun f => ∃ p q : I (a+1), p.val = f ∧ l.val ≤ q.val ∧ M i j p q) →
        R i j k l) :
    finrank K (stage D b c M) ≤ finrank K (stage D b c R) := by
  rw [(flipEquiv (stage D b c M)).finrank_eq,(flipEquiv (stage D b c R)).finrank_eq]
  apply rank_action φ
  intro τ _ B hB w P eqn N bd
  change ∀ t, Fits D b c M (switch (B t)) at hB
  change Fits D b c R (switch (extract (action P) N))
  have hA (t : τ) : Alt4 (B t) := switched _ (hB t).2.1
  refine ⟨fun i j k l nz => step i j k l (combined_mask eqn (fun p q i j => M i j p q)
    (fun t p q i j => (hB t).1 i j p q) bd (i:=k) (j:=l) (k:=i) (l:=j) nz),
    switched _ (extract_alt (action_alt (combined_alt eqn hA)) N),?_⟩
  apply preserve_two (F := fun t u s v y => val (switch (B t)) u v s y) (fun t => (hB t).2.2)
    φ (inc X) 0 hx (by simp [hu])
    (fun i => Lifted (action P) (D.x i.1) (D.x i.2.2.1) (D.u i.2.1) (D.u i.2.2.2)) N w
  · intro i
    simp only [atIndex,switch_val,extract_val]
  · intro i
    simp only [atIndex,switch_val]
    exact combined_val eqn _ _ _ _ (hx _) (hx _) (hu _) (hu _)

#print axioms rank_col
#print axioms rank_row

end
end Harborth.EvenStage.OrderOne.Shift
