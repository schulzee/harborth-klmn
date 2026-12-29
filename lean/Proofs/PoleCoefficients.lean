import EvenStagePath
import FamilyMoments

/-! Coefficient projection for the original odd pole support. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {N a d L : ℕ}

lemma bounds (z : Atom a d L) :
    z.val.1.2.val ≤ a + min (L-1) (d-3) ∧ z.val.2.2.val ≤ a + min (L-1) (d-3) ∧
    z.val.1.2.val + z.val.2.2.val + 2 ≤ 2*a ∧
    z.val.1.2.val + z.val.2.1.val + 3 ≤ a+d ∧
    z.val.2.2.val + z.val.1.1.val + 3 ≤ a+d := by
  have h := z.property
  simp only [orig,caps] at h
  omega

/-- Record all coefficients of s^(a+k) with the sign from the chosen orientation. -/
def project (J : Coeff K a d L) (k : ℕ) : Coeff K a d L := fun z =>
  if z.val.1.2.val = a+k then J z else if z.val.2.2.val = a+k then -(J z) else 0

def Low (J : Coeff K a d L) :=
  ∀ z, J z ≠ 0 → z.val.1.2.val ≤ a ∧ z.val.2.2.val ≤ a

lemma low_iff (J : Coeff K a d L) :
    Low J ↔ ∀ k, 1 ≤ k → k ≤ min (L-1) (d-3) → project J k = 0 := by
  constructor
  · intro h k hk _; funext z
    by_cases hz : J z = 0
    · simp [project,hz]
    have := h z hz
    simp [project, show z.val.1.2.val ≠ a+k by omega, show z.val.2.2.val ≠ a+k by omega]
  · intro h z hz
    have := bounds z
    by_contra! bad
    by_cases h1 : a < z.val.1.2.val
    · have e := congrFun (h (z.val.1.2.val-a) (by omega) (by omega)) z
      simp [project, Nat.add_sub_of_le h1.le,hz] at e
    · have e := congrFun (h (z.val.2.2.val-a) (by omega) (by omega)) z
      simp [project, Nat.add_sub_of_le (show a ≤ z.val.2.2.val by omega),
        show z.val.1.2.val ≠ z.val.2.2.val by omega,hz] at e

lemma determines_iff (V : Submodule K (Coeff K a d L)) :
    (∀ J ∈ V, ∀ I ∈ V, (∀ k, 1 ≤ k → k ≤ min (L-1) (d-3) →
      project J k = project I k) → J = I) ↔ (∀ J ∈ V, Low J → J = 0) := by
  constructor
  · intro H J hJ h; apply H J hJ 0 V.zero_mem
    intro k hk hb; rw [(low_iff J).mp h k hk hb]
    funext; simp [project]
  · intro H J hJ I hI h; apply sub_eq_zero.mp
    apply H _ (V.sub_mem hJ hI)
    rw [low_iff]
    intro k hk hb
    have eq : project (J-I) k = project J k - project I k := by
      funext z
      simp only [project, Pi.sub_apply]
      split_ifs <;> ring
    rw [eq,h k hk hb,sub_self]

lemma determines_two (V : Submodule K (Coeff K a d 2)) (h : ∀ J ∈ V, Low J → J = 0) :
    ∀ J ∈ V, ∀ I ∈ V, project J 1 = project I 1 → J = I := by
  intro J hJ I hI e
  apply (determines_iff V).mpr h J hJ I hI
  intro k hk hb
  rwa [show k = 1 by omega]

lemma empty_window (V : Submodule K (Coeff K a d L)) (h : ∀ J ∈ V, Low J → J = 0)
    (hb : L ≤ 1 ∨ d ≤ 3) : V = ⊥ := by
  apply eq_bot_iff.mpr
  intro J hJ
  exact h J hJ ((low_iff J).mpr (by intros; omega))

end
end Harborth.PoleCoefficients
