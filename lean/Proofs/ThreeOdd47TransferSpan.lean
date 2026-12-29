import ThreeOdd47Prepare

/-! Linear span calculus for the untruncated four-variable polynomials of R96. -/
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q R : Pred} {f g : Poly a b}

theorem mono_mem {x y s t : ℕ} (h : P x y s t) :
    (mono x y s t : Poly a b) ∈ span a b P :=
  Submodule.subset_span ⟨x,y,s,t,h,rfl⟩

theorem span_mono (h : ∀ x y s t, P x y s t → Q x y s t) :
    span a b P ≤ span a b Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,s,t,p,rfl⟩
  exact mono_mem (h _ _ _ _ p)

theorem mono_mul (x y s t u v r w : ℕ) :
    (mono x y s t : Poly a b) * mono u v r w = mono (x+u) (y+v) (s+r) (t+w) := by
  simp only [mono,pow_add]; ac_rfl

theorem rev_mono (x y s t : ℕ) :
    rev (mono x y s t : Poly a b) = mono s t x y := by
  simp [rev,flip,mono,rename_X]; ac_rfl

theorem span_mul (hf : f ∈ span a b P) (hg : g ∈ span a b Q)
    (h : ∀ x y s t u v r w, P x y s t → Q u v r w → R (x+u) (y+v) (s+r) (t+w)) :
    f*g ∈ span a b R := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    induction hg using Submodule.span_induction with
    | mem g n =>
      obtain ⟨u,v,r,w,q,rfl⟩ := n
      rw [mono_mul]; exact mono_mem (h _ _ _ _ _ _ _ _ p q)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ i j => rw [mul_add]; exact Submodule.add_mem _ i j
    | smul c _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ c i
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [add_mul]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c i

theorem span_rev (hf : f ∈ span a b P)
    (h : ∀ x y s t, P x y s t → Q s t x y) : rev f ∈ span a b Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    rw [rev_mono]; exact mono_mem (h _ _ _ _ p)
  | zero => rw [rev,map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [rev,map_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [rev,map_smul]; exact Submodule.smul_mem _ c i

#print axioms span_mul
#print axioms span_rev
end
end Harborth.ThreeOdd47.Slot
