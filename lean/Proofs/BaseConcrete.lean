import BaseDelete
import BaseConnection

namespace Harborth.BasePaper
open Harborth.MainConjecture Harborth.Upper Harborth.Ribbon Harborth.Chain
noncomputable section

/-- The construction still needed from the three pencils and their kernels. -/
structure Projective (I : Triple Prop) : Prop where
  symI : ∀ {x y z}, O x → E y → O z → I x y z → I z y x
  two : ∀ {a b c w}, Good (2*a+1) (2*b+1) (2*(c+1)) w → I (2*a+1) (2*(c+1)) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : AData K a b c w), ∀ t, W.Y t = 0 → W.α t = 0
  one : ∀ {a b c w}, Good (2*a+1) (2*(b+1)) (2*(c+1)) w →
    I (2*a+1) (2*(c+1)) (2*b+1) → I (2*a+1) (2*(b+1)) (2*c+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (W : BData K a b c w), Nonempty (Opposite W.diag ((2*a+1)*(c+1)))
  three : ∀ {a b c w}, 0 < c → Good (2*a+1) (2*b+1) (2*c+1) w → I (2*a+1) (2*c) (2*b+1) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K) (W : CData K a b c w) (F : Type),
      Nonempty (∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val)

theorem Projective.geometry {I} (D : Projective I) : Geometry Good I where
  swap := by rintro _ _ _ _ ⟨P,rfl⟩; exact P.swap
  rev := by rintro _ _ _ _ ⟨P,rfl⟩; exact P.revParts
  restrict := PL.restrict
  symI := D.symI
  two := D.two
  one := D.one
  three := D.three

theorem baseReal {I} (D : Projective I) (S : Small I) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n)
    (size : l ≤ 4 ∨ (l = 5 ∧ O m ∧ O n)) :
    ordinary l m n = H l m n ∧ rectilinear l m n = H l m n := by
  by_cases h : l = 2
  · subst l; exact exactOfBound drawings a b c (two b c)
  exact main D.geometry S drawings a b c (by omega)

theorem largerReal {I P} (D : Projective I) (F : OrderFacts I P) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (size : Published l m n) :
    ordinary l m n = H l m n ∧ rectilinear l m n = H l m n :=
  connected D.geometry F a b c size

theorem allReal {I} (D : Projective I) (all : AllI I) {l m n}
    (a : 0 < l) (b : 0 < m) (c : 0 < n) :
    ordinary l m n = H l m n ∧ rectilinear l m n = H l m n :=
  allSizes D.geometry.model drawings all a b c

namespace PL
variable {l m n : ℕ} {K : Type} [Field K] [CharP K 2]
abbrev first (e : Edge l m n) := (ends e).1
abbrev lastV (e : Edge l m n) := (ends e).2

/-- The edge-pair matrix on a regular drawing in all three sizes. -/
def matrix (P : PL l m n) (K : Type) [Field K] (e d : Edge l m n) :=
  interaction K (P.pathOf e) (P.pathOf d)

theorem matrix_diag (P : PL l m n) (e : Edge l m n) : P.matrix K e e = 1 :=
  (P.simple _ _ (edge_color e)).value K

theorem matrix_free (P : PL l m n) {e d : Edge l m n} (h : Upper.Separate e d) :
    P.matrix K e d = (P.wt e d : K) :=
  interaction_eq K (P.regular _ _ _ _ (edge_color e) (edge_color d) h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem matrix_cycle (P : PL l m n) (Ψ : Edge l m n → Edge l m n → K)
    (rows : ∀ e, cycle first lastV (Ψ e)) (cols : ∀ d, cycle first lastV (fun e => Ψ e d)) :
    ∑ e, ∑ d, Ψ e d * P.matrix K e d = 0 :=
  contraction P.pos P.pathOf (fun e => P.path _ _ (edge_color e)) Ψ rows cols

theorem matrix_star (P : PL l m n) {a b c : V l m n}
    (x : color a ≠ color b) (y : color a ≠ color c) (z : b ≠ c) :
    interaction K (P.pieces a b) (P.pieces a c) =
      if P.order a b < P.order a c then 1 else 0 := by
  rw [(P.spokes a b c x y z).value K]
  simp

omit [CharP K 2] in
lemma cycle_mul {z : Edge l m n → K} (h : cycle first lastV z) (a : K) :
    cycle first lastV (fun e => a * z e) := by
  intro v
  have eq := congrArg (fun t => a * t) (h v)
  simpa only [mul_add,Finset.mul_sum,mul_ite,mul_zero] using eq

theorem matrix_product (P : PL l m n) {x y : Edge l m n → K}
    (hx : cycle first lastV x) (hy : cycle first lastV y) :
    ∑ e, ∑ d, x e * y d * P.matrix K e d = 0 := by
  apply P.matrix_cycle (fun e d => x e * y d)
  · exact fun e => cycle_mul hy (x e)
  · intro d
    simpa only [mul_comm (y d)] using cycle_mul hx (y d)

set_option maxHeartbeats 1200000 in
/-- The unpartitioned crossing identity of §3.2 now follows from the
single-coordinate cycle conditions on the actual polygonal drawing. -/
theorem matrix_tensor (P : PL l m n) {I J : Type} [Fintype I] [Fintype J]
    (x : I → Edge l m n → K) (y : J → Edge l m n → K) (μ : Edge l m n → K)
    (cl : ∀ i j, cycle first lastV (fun e => μ e * x i e * y j e))
    (F : I × I → K) (Z : J × J → K) :
    ∑ e, ∑ d, μ e * μ d * tensorEval x F e d * tensorEval y Z d e * P.matrix K e d = 0 := by
  have h := ribbonTensor x y μ (fun p => P.matrix K p.1 p.2)
    (fun i j k t => by rw [Fintype.sum_prod_type]; exact P.matrix_product (x := fun e => μ e * x i e * y j e) (y := fun e => μ e * x k e * y t e) (cl i j) (cl k t)) F Z
  rw [Fintype.sum_prod_type] at h
  exact h

omit [CharP K 2] in
theorem matrix_rev_first (P : PL l m n) {a b : V l m n} (h : color a ≠ color b)
    (s : List Segment) :
    interaction K (P.pieces b a) s = interaction K (P.pieces a b) s := by
  simp [P.rev a b h, interaction]

omit [CharP K 2] in
theorem matrix_rev_second (P : PL l m n) {a b : V l m n} (h : color a ≠ color b)
    (s : List Segment) :
    interaction K s (P.pieces b a) = interaction K s (P.pieces a b) := by
  simp [P.rev a b h, interaction]

end PL
#print axioms PL.matrix_tensor
#print axioms baseReal
#print axioms largerReal
#print axioms allReal
#print axioms PL.matrix_cycle
end
end Harborth.BasePaper
