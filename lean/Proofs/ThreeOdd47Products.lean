import ThreeOdd47Like
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f : Poly a b}

theorem mono_span (x y s t : ℕ) (h : f ∈ span a b P)
    (g : ∀ i j k l, P i j k l → Q (x+i) (y+j) (s+k) (t+l)) :
    mono x y s t * f ∈ span a b Q := by
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,u,rfl⟩ := e
    rw [mono_mul]; exact mono_mem (g i j k l u)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [mul_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ c i

theorem vtest (d g h : ℕ) (hf : f ∈ span a b P)
    (u : ∀ x y s t, P x y s t → Q (g+(d+s)) (h+(d+t)) (d+x) (d+y)) :
    v^d * (mono g h 0 0 * rev (v^d * f)) ∈ span a b Q := by
  induction hf using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,z,rfl⟩ := e
    rw [v_pow,mono_mul,rev_mono,mono_mul,mono_mul]
    simp only [zero_add]
    exact mono_mem (u i j k l z)
  | zero => simp [rev]
  | add _ _ _ _ i j =>
    simp only [rev,mul_add,map_add] at *
    exact Submodule.add_mem _ i j
  | smul c _ _ i =>
    simp only [rev,mul_smul_comm,map_smul] at *
    exact Submodule.smul_mem _ c i

theorem early_free (G : B1 a b 1) (d i g h : ℕ) {p : Poly a b}
    (hf : f ∈ span a b P) (hp : p ∈ span a b Q)
    (u : ∀ x y s t X Y S T, P x y s t → Q X Y S T →
      i+s+X+1 < 2*a ∧ i+t+Y+1 < 2*b) :
    M G (wz * ((v^i * f) * (mono g h 0 0 * rev (v^d * p)))) = 0 := by
  apply pre_free
  rw [v_pow,v_pow]
  have h₁ := mono_span 0 0 i i (Q:=fun _ _ s t => ∃ x y S T, P x y S T ∧ s=i+S ∧ t=i+T) hf
    (by intros x y s t hp; exact ⟨x,y,s,t,hp,rfl,rfl⟩)
  have h₂ := mono_span 0 0 d d (Q:=fun x y _ _ => ∃ s t, Q x y s t) hp
    (by intros x y s t hq; exact ⟨s,t,by simpa⟩)
  have h₃ := span_rev (Q:=fun _ _ s t => ∃ u v, Q s t u v) h₂ (by intros; assumption)
  have h₄ := mono_span g h 0 0 (Q:=fun _ _ s t => ∃ u v, Q s t u v) h₃ (by simp)
  apply span_mul h₁ h₄
  rintro _ _ _ _ _ _ x y ⟨X,Y,S,T,p,rfl,rfl⟩ ⟨s,t,q⟩
  exact u X Y S T x y s t p q

#print axioms early_free
#print axioms vtest
end
end Harborth.ThreeOdd47.Slot
