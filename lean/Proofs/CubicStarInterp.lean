import CubicStarTop
import ResidueDoubleFactor
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.ResidueDouble Polynomial
noncomputable section
variable {K : Type} [Field K] {C : Coeff K 5 4 3}

lemma power {n m : ℕ} (hn : n ≤ m) (c : K) : Deg m (fun x => c*x^n) :=
  ⟨Polynomial.C c * X^n, (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hn),
    by intro x; simp⟩

def piece (p q : Slot 5 4 3) (s v y : K) :=
  if p.1.val = 6 then s^p.2.val * term q v y else 0

lemma piece_s (p q : Slot 5 4 3) (v y : K) : Deg 7 (fun s => piece p q s v y) := by
  unfold piece
  by_cases e : p.1.val = 6
  · simp only [if_pos e]
    exact (power (show p.2.val ≤ 7 by have := p.2.isLt; omega) (term q v y)).eq
      (fun s => mul_comm _ _)
  simp only [if_neg e]
  exact ⟨0,by simp,by simp⟩

lemma piece_v (p q : Slot 5 4 3) (s y : K) : Deg 6 (fun v => piece p q s v y) := by
  unfold piece term
  by_cases e : p.1.val = 6
  · simp only [if_pos e]
    exact (power (show q.1.val ≤ 6 by have := q.1.isLt; omega) (s^p.2.val*y^q.2.val)).eq
      (fun _ => by ring)
  simp only [if_neg e]
  exact ⟨0,by simp,by simp⟩

lemma piece_y (p q : Slot 5 4 3) (s v : K) : Deg 7 (fun y => piece p q s v y) := by
  unfold piece term
  by_cases e : p.1.val = 6
  · simp only [if_pos e]
    exact (power (show q.2.val ≤ 7 by have := q.2.isLt; omega) (s^p.2.val*v^q.1.val)).eq
      (fun _ => mul_assoc _ _ _)
  simp only [if_neg e]
  exact ⟨0,by simp,by simp⟩

theorem interpolate {x : Fin 11 → K} {u : Fin 8 → K} (hx : Function.Injective x)
    (hu : Function.Injective u) {w : K}
    (z : ∀ i j k, i ≠ k → top C (x i) (u j) (x k) = w*(x i)^3) :
    ∀ s v y, top C s v y = w*s^3 := by
  intro s v y
  have dy : Deg 7 (fun y => top C s v y) :=
    Deg.sum fun t => ((piece_y t.val.1 t.val.2 s v).sub (piece_y t.val.2 t.val.1 s v)).scale (C t)
  have dc (n : ℕ) : Deg n (fun _ : K => w*s^3) := ⟨Polynomial.C (w*s^3),by rw [natDegree_C]; omega,by simp⟩
  apply sub_eq_zero.mp
  refine (dy.sub (dc 7)).zero hx (by simp) ?_ y
  intro k
  have dv : Deg 6 (fun v => top C s v (x k)) :=
    Deg.sum fun t => ((piece_v t.val.1 t.val.2 s (x k)).sub
      (piece_v t.val.2 t.val.1 s (x k))).scale (C t)
  refine (dv.sub (dc 6)).zero hu (by simp) ?_ v
  intro j
  have ds : Deg 7 (fun s => top C s (u j) (x k)) :=
    Deg.sum fun t => ((piece_s t.val.1 t.val.2 (u j) (x k)).sub
      (piece_s t.val.2 t.val.1 (u j) (x k))).scale (C t)
  refine (ds.sub (power (show 3 ≤ 7 by decide) w)).zero
    (hx.comp (show Function.Injective k.succAbove from Fin.succAbove_right_injective)) (by simp) ?_ s
  intro i
  exact sub_eq_zero.mpr (z _ _ _ (k.succAbove_ne i))
end
end Harborth.BasePaper.Spoke.Cubic
