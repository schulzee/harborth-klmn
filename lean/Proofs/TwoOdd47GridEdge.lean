import TwoOdd47GridShift
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial

theorem PosA.shape (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ) :
    (z.shift hm).e i ∈ span a b (shapeB a b i) := by
  apply Submodule.add_mem
  · by_cases h : j < i+1
    · simp [q,h]
    rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.parts hm (i+1)).2 (by unfold shapeB lastA;intros;omega)
  by_cases h : i=0 ∨ j < i
  · simp [p,h]
  exact span_mono (by unfold firstA shapeB;intros;omega) (z.parts hm i).1

theorem PosA.free (z : PosA G j T) (hm : 1 ≤ b) (i : ℕ)
    {E : Poly a b} (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * z.p hm i * E) = 0 ∧ M G (wz * z.q hm i * E) = 0 := by
  rw [mul_assoc,mul_assoc wz]
  exact ⟨pre_free G (span_mul (z.parts hm i).1 he (by unfold firstA;intros;omega)),
    pre_free G (span_mul (z.parts hm i).2 he (by unfold lastA;intros;omega))⟩

theorem PosA.basic (z : PosA G j T) (i : ℕ) {x y s t : ℕ}
    (hx : x < a+j) (_hy : y < b+j) (hs : s ≤ a) (_ht : t ≤ b) (hl : y+1 < b+j ∧ t < b) :
    M G (wz * T.r i * mono x y s t) = 0 := by
  by_cases hi : j < i
  · simp [z.high i hi]
  have mem : eta * mono x y s t ∈ span a b (box a b j) := by
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul,mono_mul,mono_mul]
    exact Submodule.add_mem _ (mono_mem (by unfold box;omega)) (mono_mem (by unfold box;omega))
  have e := z.test (j-i) _ mem (by intro p q r; simp [atPair,eta,CharTwo.add_self_eq_zero])
  rw [z.tail i (by omega)] at e
  rw [←e];congr 1;change xi * eta * _ * _ = _;ring

theorem PosA.edge (z : PosA G j T) (hm : 1 ≤ b) (hj : 1 ≤ j)
    (x y u : ℕ) (hx : x < a+j) (hy : y < b+j) (hu : u < a) :
    M G (wz * (z.shift hm).r j * mono x y u b) = 0 := by
  let E : Poly a b := mono x y u (b-1)
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have test : M G (wz * T.r j * E) = 0 := by
    rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]
    have lo : M G (xi * T.e j * mono x (y+1) u (b-1)) = 0 := by
      rw [mul_assoc]
      apply free_target
      apply span_mul Lim.xi_mem (R:=fun _ _ s t => s < 2*a ∧ t < 2*b)
        (span_mul (R:=fun _ _ s t => s+1 < 2*a ∧ t < 2*b) (z.kind j) (mono_mem (P:=fun _ _ s t => s < a ∧ t < b) (by omega))
        (by unfold kindA;intros;omega)) (by intros;omega)
    have sum : eta * E = mono x (y+1) u (b-1) + mono x y u b := by
      conv_rhs => rhs; arg 4; rw [show b=b-1+1 by omega]
      simp only [eta,E,mono,pow_succ];ring
    rw [show wz * T.e j * E = xi * T.e j * (eta * E) by change xi * eta * _ * _ = _;ring,
      sum,mul_add,map_add,lo,z.primary x y u hx hy hu,add_zero]
  have eq : mono x y u b = X 3 * E := by
    conv_lhs => arg 4; rw [show b=b-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc, mul_assoc wz, mul_comm _ (X 3),z.shift_at hm hj,mul_add,add_mul,map_add,
    test,(z.free hm j mem).2,add_zero]

#print axioms PosA.edge


theorem PosB.shape (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ) :
    (z.shift hm).e i ∈ span a b (shapeA a b i) := by
  apply Submodule.add_mem
  · by_cases h : j < i+1
    · simp [q,h]
    rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.parts hm (i+1)).2 (by unfold shapeA lastB;intros;omega)
  by_cases h : i=0 ∨ j < i
  · simp [p,h]
  exact span_mono (by unfold firstB shapeA;intros;omega) (z.parts hm i).1

theorem PosB.free (z : PosB G j T) (hm : 1 ≤ a) (i : ℕ)
    {E : Poly a b} (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * z.p hm i * E) = 0 ∧ M G (wz * z.q hm i * E) = 0 := by
  rw [mul_assoc,mul_assoc wz]
  exact ⟨pre_free G (span_mul (z.parts hm i).1 he (by unfold firstB;intros;omega)),
    pre_free G (span_mul (z.parts hm i).2 he (by unfold lastB;intros;omega))⟩

theorem PosB.basic (z : PosB G j T) (i : ℕ) {x y s t : ℕ}
    (_hx : x < a+j) (hy : y < b+j) (_hs : s ≤ a) (ht : t ≤ b) (hl : x+1 < a+j ∧ s < a) :
    M G (wz * T.r i * mono x y s t) = 0 := by
  by_cases hi : j < i
  · simp [z.high i hi]
  have mem : xi * mono x y s t ∈ span a b (box a b j) := by
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul,mono_mul,mono_mul]
    exact Submodule.add_mem _ (mono_mem (by unfold box;omega)) (mono_mem (by unfold box;omega))
  have e := z.test (j-i) _ mem (by intro p q r; simp [atPair,xi,CharTwo.add_self_eq_zero])
  rw [z.tail i (by omega)] at e
  rw [←e];congr 1;change xi * eta * _ * _ = _;ring

theorem PosB.edge (z : PosB G j T) (hm : 1 ≤ a) (hj : 1 ≤ j)
    (x y u : ℕ) (hx : x < a+j) (hy : y < b+j) (hu : u < b) :
    M G (wz * (z.shift hm).r j * mono x y a u) = 0 := by
  let E : Poly a b := mono x y (a-1) u
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have test : M G (wz * T.r j * E) = 0 := by
    rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]
    have lo : M G (eta * T.e j * mono (x+1) y (a-1) u) = 0 := by
      rw [mul_assoc]
      apply free_target
      apply span_mul Lim.eta_mem (R:=fun _ _ s t => s < 2*a ∧ t < 2*b)
        (span_mul (R:=fun _ _ s t => s < 2*a ∧ t+1 < 2*b) (z.kind j) (mono_mem (P:=fun _ _ s t => s < a ∧ t < b) (by omega))
        (by unfold kindB;intros;omega)) (by intros;omega)
    have sum : xi * E = mono (x+1) y (a-1) u + mono x y a u := by
      conv_rhs => rhs; arg 3; rw [show a=a-1+1 by omega]
      simp only [xi,E,mono,pow_succ];ring
    rw [show wz * T.e j * E = eta * T.e j * (xi * E) by change xi * eta * _ * _ = _;ring,
      sum,mul_add,map_add,lo,z.primary x y u hx hy hu,add_zero]
  have eq : mono x y a u = X 2 * E := by
    conv_lhs => arg 3; rw [show a=a-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc, mul_assoc wz, mul_comm _ (X 2),z.shift_at hm hj,mul_add,add_mul,map_add,
    test,(z.free hm j mem).2,add_zero]

#print axioms PosB.edge

end
end Harborth.TwoOdd47
