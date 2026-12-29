import TenSlice
import TenCaps
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]
open Polynomial
set_option maxHeartbeats 1600000

def Original (A : Arr K) := ∀ i j k l, A i j k l ≠ 0 →
    orig 4 5 2 ((i.val:ℤ)-5+1) ((k.val:ℤ)-4+1) ((j.val:ℤ)-5+1) ((l.val:ℤ)-4+1)
def Column (A : Arr K) := ∀ i j k l, A i j k l ≠ 0 → CapCol i.val j.val k.val l.val

/-- The coefficient immediately below the top degree has the same edge
coefficient in column 6 as the leading member in column 5. -/
structure Pen (A P : Arr K) : Prop where
  edge : ∀ j l, P 6 j 4 l = A 5 j 4 l
  band : ∀ j k l, P 6 j k l ≠ 0 → 2 ≤ k.val ∧ k.val ≤ 4 ∧ l.val = 0

variable {φ : K →+* Fr K} {c : Fr K} {A : Arr K} {B : Box K[X] 4 5}

lemma action_six (B : Box K[X] 4 5) (j k l) :
    action B 6 j k l = slice B j k l 6 := by
  unfold action
  rw [Finset.sum_eq_single_of_mem (6 : I 6) (Finset.mem_univ _),bin_one,mul_one]
  · rfl
  intro i _ hi
  have h : i.val ≠ 6 := fun e => hi (Fin.ext e)
  rw [bin_zero _ _ (show i.val < (6 : I 6).val by change i.val < 6; omega),mul_zero]

lemma penultimate (cap : Original A) (eqn : Scaled φ c A B) (N : ℕ)
    (bd : ∀ i j k l, (action B i j k l).natDegree ≤ N) :
    Pen (extract (action B) N) (extract (action B) (N-1)) := by
  have low (k : I 5) (p q : I 6) (l : I 5) (nz : B p q k l ≠ 0) : k.val ≤ p.val + 3 := by
    have h := cap p q k l (eqn.src nz)
    unfold orig at h
    omega
  constructor
  · intro j l
    have s (p q : I 6) (_ : j.val ≤ q.val) (nz : B p q 4 l ≠ 0) :
        1 ≤ p.val ∧ p.val ≤ (6 : I 6).val := by
      have h := low 4 p q l nz
      change 4 ≤ _ at h
      change _ ∧ _ ≤ 6
      omega
    have b := fun p => bd p j 4 l
    rw [edge_action 5 6 j 4 l 1 rfl s b,extract,action_six,coeff_X_pow_mul']
    by_cases h : 1 ≤ N
    · simp [h]
    rw [if_neg h]
    exact edge_bound 5 6 j 4 l 1 rfl s b (N-1) (by omega)
  · intro j k l nz
    obtain ⟨p,q,le,_,e⟩ := lower nz
    change 6 ≤ p.val at le
    have h := cap p q k l (eqn.src e)
    unfold orig caps at h
    refine ⟨by omega,?_,by omega⟩
    by_contra gt
    apply nz
    rw [extract,action_six]
    refine edge_bound 4 6 j k l 2 rfl ?_ (fun i => bd i j k l) (N-1) (by omega)
    intro r t _ v
    have := low k r t l v
    change _ ∧ _ ≤ 6
    omega
#print axioms penultimate

end
end Harborth.EvenStage.Ten

