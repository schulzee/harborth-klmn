import TenScale
import TenCaps

/-! Each coefficient of either translated family satisfies the enlarged
system, including coefficients below the highest translation degree. -/
namespace Harborth.EvenStage.Ten
open Polynomial OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {D : Data K 9 10} {r : Row} {t : Col}
    {A : Arr K} {φ : K →+* Fr K} {c : Fr K}
set_option maxHeartbeats 1500000

private lemma pull_fit (fit : Fits (D.along (root r t)) A)
    (B : Arr K) (cap : ∀ i j k l, B i j k l ≠ 0 → Cap i.val j.val k.val l.val)
    (alt : Alt4 B) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x)
    (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Row → Col → Row → Col → K[X]) (N : ℕ)
    (ev : ∀ p i q j, Ten.eval B (D.u i) (D.x p) (D.u j) (D.x q) = (P p i q j).coeff N)
    (he : ∀ p i q j, inc (P p i q j) = c * φ (Ten.eval A (D.u i) (D.x p) (D.u j) (D.x q))) :
    Fits (D.along (root r t)) B := by
  refine ⟨cap,alt,?_,?_⟩
  · intro p i q j pn ij bit
    have hc : Ten.eval A (D.u i) (D.x p) (D.u j) (D.x q) = 0 :=
      fit.cross p i q j pn ij bit
    have z : P p i q j = 0 := by
      apply inc_inj
      rw [he,hc,map_zero,mul_zero,map_zero]
    exact (ev p i q j).trans (by rw [z,coeff_zero])
  · intro b hb p q k l hp hq hk hl
    have key := Eight.Odd.pull_coeff (a:=4) (d:=5) D r t (F:=Ten.eval A) (G:=Ten.eval B)
      φ x y hx hu (fun i => P i.1 i.2.1 i.2.2.1 i.2.2.2) N c
      (fun _ => ev _ _ _ _) (fun _ => he _ _ _ _) p q k l
      (fun p' hp' q' hq' k' hk' l' hl' => by
        rw [Eight.Odd.keySum_quad]
        exact fit.keys b hb p' q' k' l' (by omega) (by omega) (by omega) (by omega))
    rw [Eight.Odd.keySum_quad] at key
    exact key

lemma fits_col {B : Box K[X] 4 5} (fit : Fits (D.along (root r t)) A) (eqn : Scaled φ c A B)
    (hx : ∀ i, φ (D.x i) = base (D.x i)) (hu : ∀ i, φ (D.u i) = base (D.u i) + inc X)
    (N : ℕ) : Fits (D.along (root r t)) (extract (action B) N) := by
  refine pull_fit (φ:=φ) (c:=c) fit _ ?_ (extract_alt (action_alt (eqn.alt fit.alt)) N)
    0 (inc X) (by simp [hx]) hu
    (fun p i q j => Lifted (action B) (D.u i) (D.u j) (D.x p) (D.x q)) N
    (fun _ _ _ _ => extract_val _ _ _ _ _ _)
    (fun p i q j => eqn.evaluation _ _ _ _ (hu i) (hu j) (hx p) (hx q))
  intro i j k l nz
  obtain ⟨p,q,hp,hq,ne⟩ := lower nz
  have h := fit.cap _ _ _ _ (eqn.src ne)
  unfold Cap at *
  omega

lemma fits_row {B : Box K[X] 5 4} (fit : Fits (D.along (root r t)) A)
    (eqn : Scaled φ c (OrderOne.Shift.switch A) B)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + inc X) (hu : ∀ i, φ (D.u i) = base (D.u i))
    (N : ℕ) : Fits (D.along (root r t)) (OrderOne.Shift.switch (extract (action B) N)) := by
  refine pull_fit (φ:=φ) (c:=c) fit _ ?_
    (switched _ (extract_alt (action_alt (eqn.alt (switched _ fit.alt))) N))
    (inc X) 0 hx (by simp [hu])
    (fun p i q j => Lifted (action B) (D.x p) (D.x q) (D.u i) (D.u j)) N ?_ ?_
  · intro i j k l nz
    change extract (action B) N k l i j ≠ 0 at nz
    obtain ⟨p,q,hp,hq,ne⟩ := lower nz
    have h := fit.cap i j p q (eqn.src ne)
    unfold Cap at *
    omega
  · intro p i q j
    rw [Ten.eval,switch_val,extract_val]
  · intro p i q j
    rw [eqn.evaluation _ _ _ _ (hx p) (hx q) (hu i) (hu j),switch_val]
    rfl

#print axioms fits_col
#print axioms fits_row

end
end Harborth.EvenStage.Ten
