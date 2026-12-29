import StripDiv
import StripJoint
import StripSupportLine

/-! Card 120, Theorem 8. Vanishing on a whole strip implies a zero
kernel once the single-division theorem is available on this drawing. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

lemma degree_descent (i : Fin 4) (δ M : Collision.Poly K) (P : Collision.Poly K → Prop)
    (nz : M ≠ 0) (lt : degreeOf i M < degreeOf i δ)
    (step : ∀ Q, P (δ*Q) → P (M*Q)) (div : ∀ J, P J → δ ∣ J) :
    ∀ J, P J → J = 0 := by
  have nd : δ ≠ 0 := by
    rintro rfl
    simp at lt
  intro J
  induction J using WellFounded.induction (measure (degreeOf i)).wf with
  | h J ih =>
    intro hJ
    obtain ⟨Q,rfl⟩ := div J hJ
    by_cases h : Q = 0
    · simp [h]
    have low : degreeOf i (M*Q) < degreeOf i (δ*Q) := by
      rw [degreeOf_mul_eq nz h,degreeOf_mul_eq nd h]
      exact Nat.add_lt_add_right lt _
    exact (mul_ne_zero nz h (ih (M*Q) low (step Q hJ))).elim

variable (L : Nodes K l m n) (D : TripArc.Stars l m n)

lemma embed_C {Q : Collision.Poly K} (hQ : Ker L D a b c Q) :
    Ker L D a b (c+1) (X 1 * X 3 * Q) := by
  obtain ⟨sup,⟨sym,alt⟩,contact⟩ := hQ
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro t ht
    simp only [X,monomial_mul,one_mul] at ht
    obtain ⟨w,hw,rfl⟩ := shift_back ht
    have h := sup w hw
    simp [allowed] at h ⊢
    omega
  · rw [map_mul,sym,map_mul]
    simp [swapSlots,mul_comm]
  · rw [map_mul,alt,mul_zero]
  intro e f meets
  have z := contact e f meets
  unfold value at *
  rw [map_mul,z,mul_zero]

lemma degree_C : degreeOf 0 (δC K) = 1 := by
  have a : degreeOf (0 : Fin 4) (X 0 * X 3 : Collision.Poly K) = 1 := by
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self]
  have b : degreeOf (0 : Fin 4) (X 2 * X 1 : Collision.Poly K) = 0 := by
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_of_ne (by decide)]
  have lt : degreeOf (0 : Fin 4) (X 2 * X 1 : Collision.Poly K) < degreeOf 0 (X 0 * X 3 : Collision.Poly K) := by rw [a,b]; decide
  rw [δC,degreeOf_add_eq_of_degreeOf_lt lt,a]

theorem zero_C
    (down : ∀ Q, Ker L D a b (c+1) (δC K * Q) → Ker L D a b c Q)
    (div : ∀ J, Ker L D a b (c+1) J → δC K ∣ J) :
    ∀ J, Ker L D a b (c+1) J → J = 0 := by
  apply degree_descent 0 (δC K) (X 1 * X 3) _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    _ (fun Q h => embed_C L D (down Q h)) div
  rw [degree_C,degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_of_ne (by decide)]
  decide

variable [CharP K 2] [Infinite K]

theorem joint_C
    (down : ∀ Q, Ker L D a b (c+1) (δC K * Q) → Ker L D a b c Q)
    (strip : ∀ J, Ker L D a b (c+1) J → Vanishes (δC K) J) :
    Joint L D a b (c+1) :=
  (joint_iff_ker L D a b (c+1)).mpr (zero_C L D down (fun J h => δC_dvd (strip J h)))

omit [Infinite K] in
theorem joint_iff_div_C
    (down : ∀ Q, Ker L D a b (c+1) (δC K * Q) → Ker L D a b c Q) :
    Joint L D a b (c+1) ↔ ∀ J, Ker L D a b (c+1) J → δC K ∣ J := by
  rw [joint_iff_ker]
  exact ⟨fun z J h => by rw [z J h]; exact dvd_zero _,zero_C L D down⟩

theorem joint_iff_strip_C
    (down : ∀ Q, Ker L D a b (c+1) (δC K * Q) → Ker L D a b c Q) :
    Joint L D a b (c+1) ↔ ∀ J, Ker L D a b (c+1) J → Vanishes (δC K) J := by
  refine ⟨fun h J k => ?_,joint_C L D down⟩
  rw [(joint_iff_ker L D a b (c+1)).mp h J k]
  simp [Vanishes,value]

theorem joint_iff_lines_C
    (down : ∀ Q, Ker L D a b (c+1) (δC K * Q) → Ker L D a b c Q) :
    Joint L D a b (c+1) ↔ ∀ J, Ker L D a b (c+1) J →
      ∀ u v w, value J (u,w*u) (v,w*v) = 0 := by
  constructor
  · intro h J k u v w
    rw [(joint_iff_ker L D a b (c+1)).mp h J k]
    simp [value]
  exact fun lines => (joint_iff_div_C L D down).mpr fun J k => δC_dvd_of_lines (lines J k)

#print axioms degree_descent
#print axioms zero_C
#print axioms joint_C
#print axioms joint_iff_div_C
#print axioms joint_iff_strip_C
#print axioms joint_iff_lines_C
end
end Harborth.BasePaper.Pencil.Strip
