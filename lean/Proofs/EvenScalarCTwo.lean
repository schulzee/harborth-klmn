import EvenScalarSecondRows
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K}
variable (T : Fin (2*a) → Tournament (Fin (2*d))) {J : ℕ → Coeff K}

def IndependentCols (G : Grid K (2*a) (2*d)) :=
  ∃ ι : GenField (2*d) (ZMod 2) →+* K, ι ∘ genNodes (2*d) (ZMod 2) = G.u

theorem terminal (hd : 3 ≤ d) (cols : G.IndependentCols)
    {F : Fin (2*a) → BivPoly K (d-1) (d-2)}
    (c : G.StageC φ (P₂ a d (J i)) (EvenStage.Z T G.s G.u (fun b => evalBiv (F b)))) :
    F = 0 := by
  obtain ⟨ι,eq⟩ := cols
  apply last_detector (by omega) ι T _ G.hs
  rw [eq]
  intro p hp q hq k hk l hl
  have z := c p hp.le q hq k hk l hl
  simpa [P₂,hp,hq,mom,H] using z

theorem value_zero [Infinite K] {n : ℕ} {f : EvenStage.Tri K n}
    (z : ∀ u v, EvenStage.Tri.value f u v = 0) (p q : Fin n) : f p q = 0 := by
  have eq (u v : K) : (∑ j : Fin n, (∑ k, f j k * v^k.val) * u^j.val) = 0 := by
    rw [← z u v]
    simp only [EvenStage.Tri.value,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have one (v : K) : (∑ k, f p k * v^k.val) = 0 := by
    have h := moments_of_identity (fun j => ∑ k, f j k * v^k.val) Fin.val
      (fun u => eq u v) (fun r => if r = p.val then 1 else 0)
    simpa [Fin.val_inj] using h
  have h := moments_of_identity (f p) Fin.val one (fun r => if r = q.val then 1 else 0)
  simpa [Fin.val_inj] using h

variable [CharP K 2] [Infinite K]
omit [Infinite K] in
theorem C_two (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (cols : G.IndependentCols)
    (s : StageCaps a d i (J i)) (ex : Exchange (J i))
    (st : StageA a d (G.functional φ ψ (J i)) (G.rowMoments T (J i)))
    (eq : (G.run φ ψ T J).Done G φ i) :
    (∀ r u v, EvenStage.Tri.value (G.rowQuot (J i) r) u v = 0) ∧
      G.StageC φ (P₂ a d (J i)) (fun _ _ _ => 0) := by
  have t := rowAlt ha hd ind T s ex st
  have c := C_one T ha hd ind bin s ex st eq.1
  obtain ⟨F,h,y⟩ := second_rows T hd ind bin s t c eq.2
  have z := terminal T hd cols y
  subst F
  constructor
  · intro r u v
    rw [t.value s hd,← pad_value hd (t.support s),h]
    simp [evalBiv]
  simpa [StageC,EvenStage.Z,response,evalBiv] using y

theorem row_vanish {L : Coeff K} (s : StageCaps a d i L) (ex : Exchange L)
    (z : ∀ r u v, EvenStage.Tri.value (G.rowQuot L r) u v = 0)
    (r : Fin (2*a)) (p q : ℕ) : onDiag a L (G.s r) p q = 0 := by
  have w (p q : ℕ) : onQ a d L (G.s r) p q = 0 := by
    by_cases lo : p+q+3 ≤ 2*d
    · exact value_zero (z r) ⟨p,by omega⟩ ⟨q,by omega⟩
    by_contra nz; have := onQ_cap s nz; omega
  have one (p q : ℕ) : onDiag a L (G.s r) (p+1) q = 0 := by
    cases q with
    | zero =>
      have q0 (e h : ℕ) : Q d L p 0 e h = L (p+1) e 0 h := by
        unfold Q
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
        · simp
        intro j _ ne; simp [ne]
      simpa only [onDiag,onQ,q0] using w p 0
    | succ q =>
      have h := onQ_rec s (G.s r) p q
      rw [w,w,add_zero] at h
      exact h.symm
  cases p with
  | succ p => exact one p q
  | zero =>
    cases q with
    | zero => exact onDiag_zero ex _ _
    | succ q => rw [flip ex]; exact one q 0

#print axioms C_two
#print axioms row_vanish
end
end Harborth.EvenScalar.Grid
