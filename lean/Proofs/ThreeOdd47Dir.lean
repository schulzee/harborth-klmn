import ThreeOdd47LikeProducts
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def tailA (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i < 2*a ∧ y+t+i < 2*b ∧ x+t+i < a+b ∧ y+s+i+1 < a+b

theorem boundA (hs : Lift G S) (i : ℕ) : S.A.r i ∈ span a b (tailA a b i) := by
  induction i using tail_ind S.A with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.A.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimA i)
      unfold shapeA tailA; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailA; intros; omega

def tailB (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i < 2*a ∧ y+t+i < 2*b ∧ x+t+i+1 < a+b ∧ y+s+i < a+b

theorem boundB (hs : Lift G S) (i : ℕ) : S.B.r i ∈ span a b (tailB a b i) := by
  induction i using tail_ind S.B with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.B.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimB i)
      unfold shapeB tailB; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailB; intros; omega

def tailC (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i+1 < 2*a ∧ y+t+i+1 < 2*b ∧ x+t+i+1 < a+b ∧ y+s+i+1 < a+b

theorem boundC (hs : Central G S) (i : ℕ) : S.A.r i ∈ span a b (tailC a b i) := by
  induction i using tail_ind S.A with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.A.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimA i)
      unfold tailC; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailC; intros; omega

def directed (a b : ℕ) := four a b (2*a) (2*b) (a+b) (a+b-1)
theorem bound_direct (hs : Lift G S) : S.direct ∈ directed a b := by
  unfold System.direct directed four
  apply Submodule.add_mem
  · apply span_mono _ (boundA hs 0)
    unfold tailA; intros; omega
  · apply span_rev (boundB hs 0)
    unfold tailB; intros; omega

#print axioms bound_direct
#print axioms boundC
end
end Harborth.ThreeOdd47.Slot
