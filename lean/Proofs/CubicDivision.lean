import CubicDivisionTrace

/-! K567 §6. Interpolate the common rows, divide by s+Y and repeat.
All subsequent quotients admit nine powers, so the same rational-node
lemma works throughout. The width-seven detector avoids an extra
assumption on the top column coefficient. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}
set_option maxHeartbeats 1800000

open Extract
variable [CharP K 2] [Infinite K]

lemma quotient_sym {J : Box K 7 (n+1)} {B : Box K 7 n}
    (sy : Symm J) (step : ∀ i j, Step (J i j) (B i j)) : Symm B := by
  have eq : B - flipBox B = 0 := by
    apply val_off
    intro u s v y _ ne
    have e : val B u s v y = val (flipBox B) u s v y := by
      rw [flip_eval]
      apply mul_left_cancel₀ (add_ne ne)
      rw [← row_step step,add_comm s y,← row_step step,← flip_eval J]
      rw [show flipBox J = J from funext fun f => funext fun g =>
        funext fun e => funext fun h => (sy f g e h).symm]
    simpa only [Extract.val,Pi.sub_apply,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr e
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun (sub_eq_zero.mp eq) f) g) e) h

omit [Infinite K] in
lemma quotient_cross {D : EvenStage.Data K 11 8} {J : Box K 7 (n+1)} {B : Box K 7 n}
    (cross : GridCross D J) (step : ∀ i j, Step (J i j) (B i j)) : GridCross D B := by
  intro p i q j np ni bit
  have e := cross p i q j np ni bit
  rw [row_step step] at e
  exact (mul_eq_zero.mp e).resolve_left (add_ne (D.hx.ne np))

def RowCaps (J : Box K 7 n) (b c : ℕ) : Prop :=
  ∀ f g e h, J f g e h ≠ 0 → f.val+g.val ≤ 6 ∧ e.val ≤ b ∧ h.val ≤ b ∧ e.val+h.val ≤ c

omit [Infinite K] [CharP K 2] in
lemma quotient_caps {J : Box K 7 (n+1)} {B : Box K 7 n} {b c : ℕ}
    (cap : RowCaps J (b+1) (c+1)) (step : ∀ i j, Step (J i j) (B i j)) : RowCaps B b c := by
  intro f g e h ne
  obtain ⟨⟨u,v,_,_,n₁⟩,⟨r,t,_,_,n₂⟩⟩ := (step f g).reach (i:=e) (j:=h) ne
  have := cap f g u v n₁
  have := cap f g r t n₂
  omega

variable [Algebra (MvPolynomial (Fin 11) F) K] [IsFractionRing (MvPolynomial (Fin 11) F) K]
  {D : EvenStage.Data K 11 8} {T : Fin 11 → Tournament (Fin 8)} {w : Fin 8 → F}
  (sx : D.x = Family.Cubic.nodes F K)
  (su : D.u = fun i => algebraMap (MvPolynomial (Fin 11) F) K (MvPolynomial.C (w i)))
  (mom : AllTrace D T)

variable [CharP F 2] (ind : SixColumn.Independent w)
include sx su mom ind
lemma after_first (n : ℕ) (J : Box K 7 n) (sy : Symm J)
    (cap : RowCaps J 5 7) (cr : GridCross D J) : J = 0 := by
  induction n with
  | zero => funext f g e; exact Fin.elim0 e
  | succ n ih =>
    have z := trace_vanish sx su mom ind sy cr cap
    have div (f g : Fin 7) : ∃ B : Slice K n, Step (J f g) B :=
      divide _ D.hx (by decide) (fun e h nz => by have := cap f g e h nz; omega) (z f g)
    choose B step using div
    have ne : RowCaps B 4 6 := quotient_caps cap step
    have beq := ih B (quotient_sym sy step)
      (fun f g e h nz => by have := ne f g e h nz; omega) (quotient_cross cr step)
    apply val_off
    intro u s v y _ _
    rw [row_step step,beq]
    simp [Extract.val]

theorem remaining (J : Box K 7 8) (sy : Symm J) (cap : Support 5 4 3 J)
    (cross : GridCross D J) (z : ∀ i u v, val J u (D.x i) v (D.x i) = 0) : J = 0 := by
  have bound : RowCaps J 6 8 := by
    intro f g e h ne
    have h₀ := (cap f g e h ne).1
    unfold EvenStage.caps at h₀
    omega
  have div (f g : Fin 7) : ∃ B : Slice K 7, Step (J f g) B := by
    apply divide _ D.hx (by decide) (fun e h nz => by have := bound f g e h nz; omega)
    intro i
    apply both D.hu (show 7 ≤ 8 by decide) (A:=fun a b => at2 (J a b) (D.x i) (D.x i)) _ f g
    intro p q
    rw [← Extract.rows]
    exact z i _ _
  choose B step using div
  have beq := after_first sx su mom ind 7 B (quotient_sym sy step)
    (quotient_caps bound step) (quotient_cross cross step)
  apply val_off
  intro u s v y _ _
  rw [row_step step,beq]
  simp [Extract.val]

#print axioms remaining
end
end Harborth.BasePaper.Spoke.Cubic

