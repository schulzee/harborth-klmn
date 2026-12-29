import StripTests

/-! Card 120, (T1.3). Localize one power to a chosen radial star.
Here the even part has size 2(c+1), so the two sets have sizes c and c+1. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Upper Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n a b c : ℕ}

omit [CharP K 2] in
lemma probe_radial (L : Nodes K l m n) (T : Finset (Fin n)) (i j : ℕ)
    (k : Fin n) (p : Fin l ⊕ Fin m) :
    probeC L T i j (starC k p) =
      ((∏ t ∈ T, (L.w k + L.w t)) * L.w k^j) *
      (point L (starC k p)).1^(T.card+i+j) := by
  have e : (point L (starC k p)).2 = L.w k * (point L (starC k p)).1 := by
    cases p
    · simp [point,starC,mul_div_cancel₀ _ (L.nw k)]
    · rfl
  unfold probeC lineProd
  simp only [e,← add_mul,prod_mul_distrib,prod_const,mul_pow,pow_add]
  ring

theorem localized (L : Nodes K (2*a+1) (2*b+1) (2*(c+1))) (k : Fin (2*(c+1)))
    (i : ℕ) (hi : i ≤ a+b) (T : Finset (Fin (2*(c+1)))) (hk : k ∉ T)
    (size : T.card = c ∨ T.card = c+1) :
    ∃ g, Test L a b c g ∧ (∀ t ∈ T, ∀ p, g (starC t p) = 0) ∧
      (∀ p, g (starC k p) = (point L (starC k p)).1^(c+1+i)) := by
  let x := min i b + (c+1-T.card)
  let y := i - min i b
  have deg : T.card+x+y = c+1+i := by unfold x y; omega
  let d := (∏ t ∈ T, (L.w k + L.w t)) * L.w k^y
  have nz : d ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (pow_ne_zero _ (L.nw k))
    intro t ht he
    exact hk ((L.hw (CharTwo.add_eq_zero.mp he)).symm ▸ ht)
  have test : Test L a b c (probeC L T x y) :=
    probe_test L (A:=a) (B:=b) (C:=c+1) (by omega) (by omega) (by omega) T x y
      (by unfold x; omega) (by unfold y; omega) (by omega) (by omega)
  refine ⟨fun e => d⁻¹ * probeC L T x y e,?_,?_,?_⟩
  · intro u
    convert TripArc.Stars.cycle_mul (test u) d⁻¹ using 1
    funext e
    ring
  · intro t ht p
    have zero : (∏ v ∈ T, (L.w t + L.w v)) = 0 :=
      prod_eq_zero ht (CharTwo.add_self_eq_zero _)
    dsimp only
    rw [probe_radial,zero,zero_mul,zero_mul,mul_zero]
  · intro p
    dsimp only
    rw [probe_radial,deg]
    exact inv_mul_cancel_left₀ nz _

#print axioms localized
end
end Harborth.BasePaper.Pencil.Strip
