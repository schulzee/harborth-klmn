import ConvexCutDefs
import SpokeExtractDivide

/-! Convex grids at arbitrary pole order. Division by the row difference
reduces the number of coefficient slots. The two witnesses for each
nonzero quotient coefficient preserve both mixed bounds. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}

private lemma quotient_caps {J : Extract.Box K c (n+1)} {B : Extract.Box K c n}
    (cap : Caps a d J) (div : ∀ f g, Extract.Step (J f g) (B f g)) :
    Caps a d B := by
  intro f g e h ne
  obtain ⟨⟨i,j,hi,ij,nz⟩,⟨k,l,hl,kl,nz'⟩⟩ := (div f g).reach ne
  have left := cap f g i j nz
  have right := cap f g k l nz'
  omega

private lemma quotient_symmetric [CharP K 2] [Infinite K]
    {J : Extract.Box K c (n+1)} {B : Extract.Box K c n}
    (sy : Extract.Symm J) (div : ∀ f g, Extract.Step (J f g) (B f g)) :
    Extract.Symm B := by
  have flip : Extract.flipBox J = J :=
    funext fun f => funext fun g => funext fun e => funext fun h => (sy f g e h).symm
  have z : B - Extract.flipBox B = 0 := by
    apply Extract.val_off
    intro x s y v _ ne
    have eq : Extract.val B x s y v = Extract.val (Extract.flipBox B) x s y v := by
      rw [Extract.flip_eval]
      apply mul_left_cancel₀ (Extract.add_ne ne)
      rw [← Extract.row_step div,add_comm s v,← Extract.row_step div,← Extract.flip_eval J,flip]
    simpa only [Extract.val,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr eq
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun (sub_eq_zero.mp z) f) g) e) h

theorem descent [CharP K 2] [Infinite K] (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (R : Pairing K (2*a+1) (2*d)) (hu : Function.Injective u)
    (det : ∀ {n : ℕ} (J : Extract.Box K c n), Caps a d J → Extract.Symm J →
      OffRow u t R J → ∀ i f g, Extract.at2 (J f g) (u i) (u i) = 0)
    (J : Extract.Box K c n) (cap : Caps a d J) (sy : Extract.Symm J)
    (off : OffRow u t R J) : J = 0 := by
  induction n with
  | zero =>
    funext f g e
    exact Fin.elim0 e
  | succ n ih =>
    have step (f g : Fin c) : ∃ B : Extract.Slice K n, Extract.Step (J f g) B := by
      apply Extract.divide _ hu (by omega)
      · intro e h ne
        have := (cap f g e h ne).2.1
        omega
      exact fun i => det J cap sy off i f g
    choose B div using step
    have offB : OffRow u t R B := by
      intro i j ne x y
      have z := off i j ne x y
      rw [Extract.row_step div] at z
      apply mul_left_cancel₀ (Extract.add_ne (hu.ne ne))
      rw [mul_zero,← z]
      ring
    have z := ih B (quotient_caps cap div) (quotient_symmetric sy div) offB
    apply Extract.val_off
    intro x s y v _ _
    rw [Extract.row_step div,z]
    simp [Extract.val]

#print axioms descent
end
end Harborth.BasePaper.Spoke.Convex
