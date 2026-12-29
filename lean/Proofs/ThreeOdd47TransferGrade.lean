import ThreeOdd47TransferProduct
import ThreeOdd47LikeProducts
import ThreeOdd47MaskPair

/-! Degree bookkeeping for R96 §§9.2–9.3. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}
theorem A_mem (h : Lift G S ∨ Central G S) (j : ℕ) :
    S.A.e j ∈ span a b (shapeA a b j) := by
  rcases h with h|h
  · exact h.dimA j
  · exact span_mono (by unfold shapeA; intros; omega) (h.dimA j)

theorem B_mem (h : Lift G S ∨ Central G S) (j : ℕ) :
    S.B.e j ∈ span a b (shapeB a b j) := by
  rcases h with h|h
  · exact h.dimB j
  · rw [h.dimB]; exact Submodule.zero_mem _

theorem shift_mem {x y s t : ℕ} (hf : f ∈ span a b P)
    (h : ∀ i j k l, P i j k l → Q (x+i) (y+j) (s+k) (t+l)) :
    mono x y s t * f ∈ span a b Q := by
  apply span_map (LinearMap.mul (K a b) _ (mono x y s t)) hf
  intro i j k l p
  change mono x y s t * mono i j k l ∈ _
  rw [mono_mul]; exact mono_mem (h _ _ _ _ p)

def grade (a b n : ℕ) : Pred := fun x y s t =>
  x < a ∧ x+s+n < 2*a ∧ y+t+n ≤ 2*b ∧ x+t+n < a+b ∧ y+s+n < a+b ∧
  ∃ j, x+n+j ≤ a ∧ y+n+j ≤ b ∧ s ≤ a+j ∧ t ≤ b+j ∧ j < y+t ∧
    (x+n+j < a ∨ (0 < n+j ∧ t < b+j))

theorem d_mem (h : Lift G S ∨ Central G S) (n : ℕ) :
    d S n ∈ span a b (grade a b n) := by
  unfold d
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  refine Submodule.add_mem _ (shift_mem (A_mem h n) ?_) (shift_mem (B_mem h n) ?_)
  · intro x y s t k
    unfold shapeA at k
    exact ⟨by omega,by omega,by omega,by omega,by omega,0,by omega⟩
  · intro x y s t k
    unfold shapeB at k
    exact ⟨by omega,by omega,by omega,by omega,by omega,0,by omega⟩

theorem W_mem (h : Lift G S ∨ Central G S) (n : ℕ) :
    W S n ∈ span a b (grade a b n) := by
  obtain ⟨N,hn⟩ := S.A.finite
  obtain ⟨M,hm⟩ := S.B.finite
  suffices ∀ j n, N+M ≤ n+j → W S n ∈ span a b (grade a b n) from this (N+M) n (by omega)
  intro j
  induction j with
  | zero =>
    intro n k
    simp [W,hn n (by omega),hm n (by omega)]
  | succ j ih =>
    intro n k
    rw [show W S n = d S n + v * W S (n+1) by
      unfold W d; rw [S.A.recurs n,S.B.recurs n]; ring,
      show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (d_mem h n) (shift_mem (ih (n+1) (by omega)) ?_)
    rintro x y s t ⟨_,_,_,_,_,z,hz⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,z+1,by omega⟩

theorem J_mem (h : Lift G S ∨ Central G S) :
    S.J ∈ four a b (2*a) (2*b) (a+b) (a+b) := by
  have m (n : ℕ) : S.r n ∈ span a b (fun x y s t =>
      x+s+n < 2*a ∧ y+t+n < 2*b ∧ x+t+n < a+b ∧ y+s+n < a+b) := by
    induction n using backwards S with
    | z i hi => rw [hi]; exact Submodule.zero_mem _
    | step i ih =>
      rw [recurs S i,e,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (A_mem h i))
        (span_mono ?_ (B_mem h i))) (shift_mem ih ?_)
      · unfold shapeA; intros; omega
      · unfold shapeB; intros; omega
      · intros; omega
  unfold System.J four
  exact Submodule.add_mem _ (m 0) (span_rev (m 0) (by intros; omega))

theorem xi_mem : (xi : Poly a b) ∈ span a b (fun x y s t => x+s=1 ∧ y+t=0) := by
  rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

#print axioms W_mem
#print axioms J_mem
end
end Harborth.ThreeOdd47.Slot.Transfer
