import SplitAllTriangle

namespace Harborth.SplitAll
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n N a b p : ℕ}
variable {x : Fin n → K} {y : Fin N → K}
variable {Q : K → K → K → K}

/-- Outer quota q=p+1. The middle argument is the outer target. -/
def Tests (x : Fin n → K) (y : Fin N → K) (a b p : ℕ)
    (M : Fin N → Fin n → Fin n → K) (Q : K → K → K → K) :=
  ∀ r l t : ℕ, r ≤ b → l ≤ a → t+p+2 ≤ N →
    ∑ z, lagrangeWeight y z * y z ^ t *
      localTest x (M z) (fun s v => Q s (y z) v) r l = 0

omit [CharP K 2] in
lemma common (hy : Function.Injective y) (box : Box a p b Q)
    (T : Fin n → Fin n → K) : Tests x y a b p (fun _ => T) Q := by
  intro r l t _ _ ht
  simp only [localTest,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have e := ((Deg.power t).mul (box.middle (x i) (x j))
    (by omega : t+p ≤ N-2)).sum hy (by omega)
  rw [← mul_zero (lagrangeWeight x i * lagrangeWeight x j * T i j *
    (x i+x j)*(x i ^ r * x j ^ l)), ← e, mul_sum]
  exact sum_congr rfl fun z _ => by unfold tested; ring

def colour (B : Fin N → Bool) (v : Bool) := univ.filter fun z => B z = v

def Pattern (M : Fin N → Fin n → Fin n → K) (B : Fin N → Bool) (C : Fin n → Bool)
    (v : Bool) : Prop := ∀ z, ∃ σ θ : Fin n → K, ∀ i j, i ≠ j →
      M z i j = (if v = B z then triangle K C i j else 0) + σ i + θ j

lemma class_tests (hx : Function.Injective x) (hy : Function.Injective y)
    (size : a+b+3 = n) (box : Box a p b Q)
    (B : Fin N → Bool) (C : Fin n → Bool) (w : Bool)
    {M : Fin N → Fin n → Fin n → K} (pat : Pattern M B C w)
    (h : Tests x y a b p M Q)
    (v : Bool) (r l t : ℕ) (hr : r ≤ b) (hl : l ≤ a) (ht : t+p+2 ≤ N) :
    ∑ z ∈ colour B v, lagrangeWeight y z * y z ^ t *
      localTest x (triangle K C) (fun s w => Q s (y z) w) r l = 0 := by
  let f (z : Fin N) := lagrangeWeight y z * y z ^ t *
      localTest x (triangle K C) (fun s w => Q s (y z) w) r l
  have e : ∑ z ∈ colour B (w), f z = 0 := by
    rw [← h r l t hr hl ht,colour,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    obtain ⟨σ,θ,g⟩ := pat z
    rw [clean_test hx (by omega) _ (box.first (y z)) (fun s => box.last s (y z))
      (by omega : r+a+3 ≤ n) (by omega : l+b+3 ≤ n) _
      (fun i j => if w = B z then triangle K C i j else 0) σ θ g]
    by_cases eq : B z = w
    · simp [f,eq]
    simp [Ne.symm eq,eq,localTest]
  by_cases eq : v = w
  · subst v; exact e
  have diff : colour B v = univ.filter (fun z => ¬B z = w) := by
    ext z; simp only [colour,mem_filter,mem_univ,true_and]
    cases v <;> cases h₁ : w <;> cases B z <;> simp_all
  have total : ∑ z, f z = 0 := common (x:=x) hy box (triangle K C) r l t hr hl ht
  unfold colour at e
  rw [← sum_filter_add_sum_filter_not univ (fun z => B z = w),e,zero_add] at total
  rw [diff]
  exact total

lemma class_roots (hx : Function.Injective x) (hy : Function.Injective y)
    (size : a+b+3 = n) (box : Box a p b Q)
    (rep : ∀ u, Rep a b (fun s w => Q s u w))
    (B : Fin N → Bool) (C : Fin n → Bool) (w : Bool)
    {M : Fin N → Fin n → Fin n → K} (pat : Pattern M B C w)
    (h : Tests x y a b p M Q)
    (v : Bool) (small : (colour B v).card+p+1 ≤ N) :
    ∀ z ∈ colour B v, ∀ s w, Q s (y z) w = 0 := by
  intro z hz
  suffices (fun s w => Q s (y z) w) = 0 from fun s w => congrFun (congrFun this s) w
  apply triangle_zero hx size C _ (rep _) (box.first _) (fun s => box.last s _)
  intro r l hr hl
  refine isolate hy le_rfl (fun z =>
    localTest x (triangle K C) (fun s w => Q s (y z) w) r l) ?_ z hz
  intro t ht
  exact class_tests hx hy size box B C w pat h v r l t hr hl (by omega)

#print axioms class_roots
end
end Harborth.SplitAll
