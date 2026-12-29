import EvenScalarCommonBridge
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d i : ℕ} {J L : Coeff K}
variable (G : Grid K (2*a) (2*d))

theorem restriction_zero (s : StageCaps a d i J) (div : Divide J L)
    (x : K) (p q : ℕ) : onDiag a J x p q = 0 := by
  by_cases big : d+2 ≤ q
  · apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro h _
    have z : J p e q h = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
    rw [z,zero_mul]
  have eq (v : K) : line (d+2) (onDiag a J x p) v = 0 := by
    rw [line_part,part_div (div.caps s) div,w,CharTwo.add_self_eq_zero,zero_mul]
  have z := moments_of_identity (fun j : Fin (d+2) => onDiag a J x p j) Fin.val eq
    (fun r => if r = q then 1 else 0)
  rw [Finset.sum_eq_single_of_mem (⟨q,by omega⟩ : Fin (d+2)) (Finset.mem_univ _)] at z
  · simpa using z
  intro j _ ne
  simp only [Ne,Fin.ext_iff] at ne
  simp [ne]

theorem quotient_zero (s : StageCaps a d i J) (div : Divide J L)
    (x : K) (p q : ℕ) : onQ a d J x p q = 0 := by
  induction q generalizing p with
  | zero =>
    have q0 (e h : ℕ) : Q d J p 0 e h = J (p+1) e 0 h := by
      unfold Q
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      intro j _ ne; simp [ne]
    simpa only [onQ,onDiag,q0] using restriction_zero s div x (p+1) 0
  | succ q ih =>
    rw [onQ_rec s,restriction_zero s div,ih,zero_add]

def moments (T : Fin (2*a) → Tournament (Fin (2*d))) (J : ℕ → Coeff K) (i j : ℕ) :=
  if j = 0 then G.rowMoments T (J i) else
    EvenStage.Z T G.s G.u (fun r => EvenStage.Tri.value
      (fun p q : Fin (2*d) => G.nextRows (J i) r p q))

theorem moments_zero (T : Fin (2*a) → Tournament (Fin (2*d))) {J : ℕ → Coeff K}
    (s : StageCaps a d i (J i)) (div : Divide (J i) (J (i+1))) (j : ℕ) :
    G.moments T J i j = fun _ _ _ => 0 := by
  have zero1 (r : Fin (2*a)) (p q : Fin (2*d)) : G.rowQuot (J i) r p q = 0 :=
    quotient_zero s div (G.s r) p q
  have zero2 (r : Fin (2*a)) (p q : Fin (2*d)) : G.nextRows (J i) r p q = 0 := by
    simp [nextRows,quotient,quotient_zero s div]
  funext p q n
  unfold moments
  split <;> simp [rowMoments,EvenStage.Z,EvenStage.response,EvenStage.Tri.value,zero1,zero2]

abbrev run (φ : Mask K (2*a) (2*d)) (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (J : ℕ → Coeff K) :=
  G.stages φ ψ J (G.moments T J)

#print axioms moments_zero
end
end Harborth.EvenScalar.Grid
