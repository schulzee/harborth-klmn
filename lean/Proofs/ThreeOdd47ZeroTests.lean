import ThreeOdd47ZeroPick
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
def smallA (a b : ℕ) := span a b (fun i j s t => i < a ∧ j < b ∧ s < a ∧ t = 0)
def smallB (a b : ℕ) := span a b (fun i j s t => i < a ∧ j < b ∧ s = 0 ∧ t < b)
def broad (a b : ℕ) := span a b (fun i j s t => i < a ∧ j ≤ b ∧ s < a ∧ t = 0)

theorem xi_mem : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
  rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem eta_mem : (eta : Poly a b) ∈ span a b (fun _ _ s t => t ≤ 1 ∧ s = 0) := by
  rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem test_left {P : Poly a b} (hp : P ∈ smallA a b) {i j s t : ℕ} (hs : s<a) (ht : t<b) :
    M G (wz * (mono 0 0 0 b * P) * mono i j s t) =
      if t+1=b then atA G (xi*P) i j s else 0 := by
  unfold smallA at hp
  have aux : xi * P * mono i j s 0 ∈ span a b (fun _ _ _ t => t = 0) :=
    span_mul (span_mul (R:=fun _ _ _ t => t=0) xi_mem hp (by intros; omega))
      (mono_mem (P:=fun _ _ _ t => t=0) rfl) (by intros; omega)
  rw [splitM]
  have eq : wz * (mono 0 0 0 b * P) * mono i j s t =
      eta * (xi * P * mono i j s 0) * mono 0 0 0 (b+t) := by
    change xi * eta * _ * _ = _
    simp only [mono,pow_add,pow_zero]; ring
  rw [eq,cutA_pick G aux (by omega),cutA_test]; simp only [show (b+t+1=2*b) ↔ (t+1=b) by omega]
  rw [← eq,cutB_free,add_zero]
  change xi * eta * _ * _ ∈ _
  exact span_mul (span_mul (R:=fun _ _ s _ => s≤a)
    (span_mul (R:=fun _ _ s _ => s≤1) xi_mem eta_mem (by intros; omega))
    (span_mul (R:=fun _ _ s _ => s<a) (mono_mem (P:=fun _ _ s _ => s=0) rfl) hp
      (by intros; omega)) (by intros; omega))
    (mono_mem (P:=fun _ _ s _ => s<a) hs) (by intros; omega)

theorem test_right {P : Poly a b} (hp : P ∈ smallB a b) {i j s t : ℕ} (hs : s<a) (ht : t<b) :
    M G (wz * (mono 0 0 a 0 * P) * mono i j s t) =
      if s+1=a then atB G (eta*P) i j t else 0 := by
  unfold smallB at hp
  have aux : eta * P * mono i j 0 t ∈ span a b (fun _ _ s _ => s = 0) :=
    span_mul (span_mul (R:=fun _ _ s _ => s=0) eta_mem hp (by intros; omega))
      (mono_mem (P:=fun _ _ s _ => s=0) rfl) (by intros; omega)
  rw [splitM]
  have eq : wz * (mono 0 0 a 0 * P) * mono i j s t =
      xi * (eta * P * mono i j 0 t) * mono 0 0 (a+s) 0 := by
    change xi * eta * _ * _ = _
    simp only [mono,pow_add,pow_zero]; ring
  rw [eq,cutB_pick G aux (by omega),cutB_test]; simp only [show (a+s+1=2*a) ↔ (s+1=a) by omega]
  rw [← eq,cutA_free,zero_add]
  change xi * eta * _ * _ ∈ _
  exact span_mul (span_mul (R:=fun _ _ _ t => t≤b)
    (span_mul (R:=fun _ _ _ t => t≤1) xi_mem eta_mem (by intros; omega))
    (span_mul (R:=fun _ _ _ t => t<b) (mono_mem (P:=fun _ _ _ t => t=0) rfl) hp
      (by intros; omega)) (by intros; omega))
    (mono_mem (P:=fun _ _ _ t => t<b) ht) (by intros; omega)

end
end Harborth.ThreeOdd47.Slot.Lim
