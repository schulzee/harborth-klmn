import EightLocalDefs
import OrderFreeCollision

/-! The affine quotient is tested by three-point differences. The stacked
two-column matrix has a kernel exactly when all its minors vanish.
Regular specialization therefore needs no specialization of kernel vectors. -/
namespace Harborth.EvenStage.Eight.Limit
open Harborth.Paper1 Harborth.OrderFree.Collision Finset
noncomputable section
variable {K ι : Type} [Field K] {O : Finset Ix}
set_option maxHeartbeats 1400000

abbrev Target (O : Finset Ix) := {i : Ix // i ∉ O}
abbrev Probe (ι : Type) (O : Finset Ix) := ι × Target O × Target O × Target O

def out (x w : Ix → K) (M : Mask) (r : ℕ) (j : Ix) :=
  ∑ i, w i * x i ^ 2 * (x i + x j) * x i ^ r * (M i j).toNat

def test (x : Ix → K) (F : ι → Ix → K) (p : Probe ι O) :=
  let (k,i,j,l) := p
  (x i - x j) * (F k l - F k j) - (x l - x j) * (F k i - F k j)

def col (x w : Ix → K) (M : ι → Mask) (O : Finset Ix) (r : ℕ) : Probe ι O → K :=
  test x (fun k => out x w (M k) r)

def Minor (x w : Ix → K) (M : ι → Mask) (O : Finset Ix) :=
  ∀ p q, col x w M O 0 p * col x w M O 1 q - col x w M O 1 p * col x w M O 0 q = 0

lemma combine (x w : Ix → K) (M : ι → Mask) (s t : K) (p : Probe ι O) :
    s * col x w M O 0 p + t * col x w M O 1 p =
    test x (fun k j => s * out x w (M k) 0 j + t * out x w (M k) 1 j) p := by
  unfold col test
  ring

lemma kernel_minor (x : Ix → K) (M : ι → Mask) (Q : Fin 2 → K) (ne : Q ≠ 0)
    (h : ∀ k, Kernel x (M k) O Q) : Minor x (lagrangeWeight x) M O := by
  have rel (p : Probe ι O) :
      Q 0 * col x (lagrangeWeight x) M O 0 p + Q 1 * col x (lagrangeWeight x) M O 1 p = 0 := by
    have eq (k j) : Q 0 * out x (lagrangeWeight x) (M k) 0 j +
        Q 1 * out x (lagrangeWeight x) (M k) 1 j = raw x (M k) Q j := by
      simp only [out,raw,mul_sum,← sum_add_distrib,pow_zero,pow_one]
      exact sum_congr rfl fun _ _ => by ring
    rcases p with ⟨k,i,j,l⟩
    obtain ⟨a,b,hk⟩ := h k
    rw [combine]
    simp only [test,eq,hk i i.property,hk j j.property,hk l l.property]
    ring
  intro p q
  let A := col x (lagrangeWeight x) M O 0
  let B := col x (lagrangeWeight x) M O 1
  change A p * B q - B p * A q = 0
  change ∀ p, Q 0 * A p + Q 1 * B p = 0 at rel
  by_cases z : Q 0 = 0
  · have nz : Q 1 ≠ 0 := fun e => ne (by funext i; fin_cases i; exact z; exact e)
    apply mul_left_cancel₀ nz
    linear_combination A p * rel q - A q * rel p
  apply mul_left_cancel₀ z
  linear_combination B q * rel p - B p * rel q

lemma minor_affine {x w : Ix → K} {M : ι → Mask} (h : Minor x w M O)
    (a b : Target O) (ne : x a ≠ x b) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ k, ∃ α β : K, ∀ j, j ∉ O →
      s * out x w (M k) 0 j + t * out x w (M k) 1 j = α + x j * β := by
  let A := col x w M O 0
  let B := col x w M O 1
  have dep : ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ p, s * A p + t * B p = 0 := by
    by_cases z : ∀ p, A p = 0
    · exact ⟨1,0,Or.inl one_ne_zero,fun p => by simp [z]⟩
    push Not at z
    obtain ⟨q,nq⟩ := z
    refine ⟨-B q,A q,Or.inr nq,fun p => ?_⟩
    simpa only [A,B,neg_mul,sub_eq_add_neg,add_comm] using h q p
  obtain ⟨s,t,nz,e⟩ := dep
  refine ⟨s,t,nz,fun k => ?_⟩
  let F (j) := s * out x w (M k) 0 j + t * out x w (M k) 1 j
  let β := (F a - F b) / (x a - x b)
  refine ⟨F b - x b * β,β,fun j hj => ?_⟩
  have g := e (k,a,b,⟨j,hj⟩)
  unfold A B at g
  rw [combine] at g
  change (x a - x b) * (F j - F b) - (x j - x b) * (F a - F b) = 0 at g
  have eq : β * (x a - x b) = F a - F b := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  change F j = F b - x b * β + x j * β
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination g - (x j - x b) * eq

variable [Algebra (ZMod 2) K] {u v : Ix → K}

lemma spec_col {x y w z : Ix → K} (hx : ∀ i, Spec u v (x i) (y i))
    (hw : ∀ i, Spec u v (w i) (z i)) (M : ι → Mask) (r : ℕ) (p : Probe ι O) :
    Spec u v (col x w M O r p) (col y z M O r p) := by
  have e (k j) : Spec u v (out x w (M k) r j) (out y z (M k) r j) := by
    refine Spec.sum _ fun i _ => Spec.mul
      ((((hw i).mul ((hx i).pow 2)).mul ((hx i).add (hx j))).mul ((hx i).pow r)) ?_
    cases M k i j
    · simpa using (Spec.zero (u:=u) (v:=v))
    · simpa using (Spec.one (u:=u) (v:=v))
  rcases p with ⟨k,i,j,l⟩
  exact (((hx i).sub (hx j)).mul ((e k l).sub (e k j))).sub
    (((hx l).sub (hx j)).mul ((e k i).sub (e k j)))

lemma specialize {x y w z : Ix → K} (ind : AlgebraicIndependent (ZMod 2) u)
    (hx : ∀ i, Spec u v (x i) (y i)) (hw : ∀ i, Spec u v (w i) (z i))
    {M : ι → Mask} (h : Minor x w M O) : Minor y z M O := by
  intro p q
  by_contra ne
  have e := spec_col (O:=O) hx hw M
  exact ((((e 0 p).mul (e 1 q)).sub ((e 1 p).mul (e 0 q))).ne ind ne) (h p q)

lemma scale {x w : Ix → K} {M : ι → Mask} (h : Minor x w M O) (s : K) :
    Minor x (fun i => s * w i) M O := by
  have e (k j r) : out x (fun i => s * w i) (M k) r j = s * out x w (M k) r j := by
    simp only [out,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have g (p : Probe ι O) (r : ℕ) : col x (fun i => s * w i) M O r p = s * col x w M O r p := by
    simp only [col,test,e]
    ring
  intro p q
  simp only [g]
  linear_combination s^2 * h p q

#print axioms kernel_minor
#print axioms minor_affine
#print axioms specialize
end
end Harborth.EvenStage.Eight.Limit
