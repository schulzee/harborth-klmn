import TwoOdd47GridEdge
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial

theorem PosA.above (z : PosA G j T) (hm : 1 ≤ b) (hi : j < i) :
    (z.shift hm).r i = 0 := by
  simp [shift,z.high _ (show j < i+1 by omega),p,hi]

theorem PosA.back (z : PosA G j T) (hm : 1 ≤ b) (hi : 0 < i)
    (x y u : ℕ) (hu : u < a) :
    M G (wz * (z.shift hm).r i * mono x y u b) =
      M G (wz * T.r i * mono x y u (b-1)) := by
  let E : Poly a b := mono x y u (b-1)
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have eq : mono x y u b = X 3 * E := by
    conv_lhs => arg 4;rw [show b=b-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc,mul_assoc wz,mul_comm _ (X 3),z.shift_at hm hi,mul_add,add_mul,
    map_add,(z.free hm i mem).2,add_zero]

theorem PosA.van (z : PosA G j T) (hm : 1 ≤ b) (hj : 1 ≤ j)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * (z.shift hm).r i * E) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  apply Transfer.span_test he
  intro x y s t h
  unfold testB at h
  rcases h with ⟨_,_,h|h⟩
  · simp only [shift,mul_add,add_mul,map_add]
    rw [(z.free hm i (E:=mono x y s t) (mono_mem (by omega))).1,add_zero]
    by_cases h' : j=i
    · simp [z.high (i+1) (by omega)]
    rw [← z.basic (i+1) (x:=x) (y:=y) (s:=s+1) (t:=t)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1;simp only [mono,pow_succ];ring
  obtain ⟨hi',eq,_⟩ := h
  subst t
  by_cases h' : j=i
  · subst i;exact z.edge hm hj _ _ _ (by omega) (by omega) (by omega)
  rw [z.back hm hi' _ _ _ (by omega)]
  exact z.basic i (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms PosA.van


theorem PosB.above (z : PosB G j T) (hm : 1 ≤ a) (hi : j < i) :
    (z.shift hm).r i = 0 := by
  simp [shift,z.high _ (show j < i+1 by omega),p,hi]

theorem PosB.back (z : PosB G j T) (hm : 1 ≤ a) (hi : 0 < i)
    (x y u : ℕ) (hu : u < b) :
    M G (wz * (z.shift hm).r i * mono x y a u) =
      M G (wz * T.r i * mono x y (a-1) u) := by
  let E : Poly a b := mono x y (a-1) u
  have mem : E ∈ span a b (fun _ _ s t => s < a ∧ t < b) := mono_mem (by omega)
  have eq : mono x y a u = X 2 * E := by
    conv_lhs => arg 3;rw [show a=a-1+1 by omega]
    simp only [E,mono,pow_succ];ring
  rw [eq,←mul_assoc,mul_assoc wz,mul_comm _ (X 2),z.shift_at hm hi,mul_add,add_mul,
    map_add,(z.free hm i mem).2,add_zero]

theorem PosB.van (z : PosB G j T) (hm : 1 ≤ a) (hj : 1 ≤ j)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * (z.shift hm).r i * E) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  apply Transfer.span_test he
  intro x y s t h
  unfold testA at h
  rcases h with ⟨_,_,h|h⟩
  · simp only [shift,mul_add,add_mul,map_add]
    rw [(z.free hm i (E:=mono x y s t) (mono_mem (by omega))).1,add_zero]
    by_cases h' : j=i
    · simp [z.high (i+1) (by omega)]
    rw [← z.basic (i+1) (x:=x) (y:=y) (s:=s) (t:=t+1)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1;simp only [mono,pow_succ];ring
  obtain ⟨hi',eq,_⟩ := h
  subst s
  by_cases h' : j=i
  · subst i;exact z.edge hm hj _ _ _ (by omega) (by omega) (by omega)
  rw [z.back hm hi' _ _ _ (by omega)]
  exact z.basic i (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms PosB.van

end
end Harborth.TwoOdd47
