import EvenStageHorizontal
/-! Card 202, Lemmas 7 and 8 combined. Normalize ordinary and
exchanged tiers, including the automatic tier at −L−1. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d t L : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (V : Grid K (2*d) (2*a)) (ψ : Mask K (2*d) (2*a))
variable (D Q : ℕ → EvenScalar.Tri K)

def TierInput (L : ℕ) :=
  ∀ r m k l, r ≤ d+L → k ≤ a+L → m < d+L → l < a+L →
    r+m+2 ≤ 2*d → k+l+2 ≤ 2*a → r+l+2 ≤ a+d → k+m+2 ≤ a+d →
    horizontal G φ L D r m k l + V.bracket ψ (Q k) r l m = 0

lemma horizontal_zero (hL : L < d) (h : AllU G φ L D) {r m l : ℕ} (k : ℕ)
    (hr : r < d+L) (hm : r+m+2 ≤ 2*d) (hl : r+l+2 ≤ a+d) :
    horizontal G φ L D r m k l = 0 := by
  unfold horizontal
  apply Finset.sum_eq_zero
  intro f _
  have hd : depth L d = min L (d-2) := rfl
  have one : G.μ (r+f.val+1) * G.bracket φ (D f) k m l = 0 := by
    by_cases lo : r+f.val+1+2 ≤ 2*d
    · rw [G.mu_zero lo,zero_mul]
    rw [h f (by omega) f.isLt k m (by omega) l (by omega),mul_zero]
  rw [one,zero_add]
  by_cases lo : r+f.val+2 ≤ 2*d
  · rw [G.mu_zero lo,zero_mul]
  rw [h f (by omega) f.isLt k (m+1) (by omega) l (by omega),mul_zero]

theorem initial_both [CharP K 2] (ha : L < a) (hd : L < d)
    (sep : Separates G φ L) (keys : TierInput G φ V ψ D Q L)
    (low : ∀ k < a-1-depth L d, Q k = 0)
    (ind : V.Independent) (bin : Binary ψ)
    (cap : ∀ t, 1 ≤ t → t ≤ depth L d → Expansion a d t L (Q (a-1-t))) :
    AllU G φ L D ∧ ∀ t, 1 ≤ t → t ≤ depth L d → FullBox V ψ t (Q (a-1-t)) := by
  have eq : depth L d = min L (d-2) := rfl
  have h : AllU G φ L D := by
    apply initial_strips G φ hd sep D
    intro f hf hi k hk m hm l hl
    have z := keys (2*d-2-f) m k l (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [low _ hk,bracket,H] using z
  refine ⟨h,?_⟩
  intro t ht hT
  apply vertical_boxes V ψ ind bin ht (cap t ht hT)
  intro r m l hr hm hl rm rl
  have z := keys r m (a-1-t) l hr.le (by omega) (by omega) (by omega)
    rm (by omega) rl (by omega)
  rwa [horizontal_zero G φ D hd h _ hr rm rl,zero_add] at z

#print axioms initial_both
end
end Harborth.EvenStage.General

