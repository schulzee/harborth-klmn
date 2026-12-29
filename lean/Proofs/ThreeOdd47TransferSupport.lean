import ThreeOdd47TransferSpan

/-! Support and linear maps on the monomial basis. -/
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f : Poly a b}

def expo (x y s t : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 s + Finsupp.single 3 t

theorem mono_eq (x y s t : ℕ) :
    (mono x y s t : Poly a b) = monomial (expo x y s t) 1 := by
  simp only [mono,expo,X_pow_eq_monomial,monomial_mul,one_mul]

theorem expo_back (m : Fin 4 →₀ ℕ) : expo (m 0) (m 1) (m 2) (m 3) = m := by
  ext i
  fin_cases i <;> simp [expo]

theorem span_iff :
    f ∈ span a b P ↔ ∀ m ∈ f.support, P (m 0) (m 1) (m 2) (m 3) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,h,rfl⟩ := m
      rw [mono_eq]
      simp [support_monomial,expo,h]
    | zero => simp
    | add _ _ _ _ i j =>
      intro m hm
      rcases Finset.mem_union.mp (support_add hm) with u|u
      · exact i m u
      · exact j m u
    | smul _ _ _ i => exact fun m hm => i m (support_smul hm)
  · intro h
    rw [as_sum f]
    apply Submodule.sum_mem
    intro m hm
    have v := (span a b P).smul_mem (coeff m f) (mono_mem (h m hm))
    rwa [mono_eq,expo_back,smul_monomial,smul_eq_mul,mul_one] at v

theorem span_both (h : f ∈ span a b P) (k : f ∈ span a b Q) :
    f ∈ span a b (fun x y s t => P x y s t ∧ Q x y s t) :=
  span_iff.mpr fun m hm => ⟨span_iff.mp h m hm, span_iff.mp k m hm⟩

theorem span_all (f : Poly a b) : f ∈ span a b (fun _ _ _ _ => True) :=
  span_iff.mpr fun _ _ => trivial

def onMono (T : ℕ → ℕ → ℕ → ℕ → Poly a b) : Poly a b →ₗ[K a b] Poly a b :=
  (basisMonomials (Fin 4) (K a b)).constr (K a b) fun m => T (m 0) (m 1) (m 2) (m 3)

theorem onMono_apply (T : ℕ → ℕ → ℕ → ℕ → Poly a b) (x y s t : ℕ) :
    onMono T (mono x y s t) = T x y s t := by
  rw [mono_eq]
  have h : (monomial (expo x y s t) 1 : Poly a b) =
      (basisMonomials (Fin 4) (K a b)) (expo x y s t) := by rfl
  rw [h,onMono,Module.Basis.constr_basis]
  simp [expo]

theorem span_map (T : Poly a b →ₗ[K a b] Poly a b) (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → T (mono x y s t) ∈ span a b Q) :
    T f ∈ span a b Q := by
  induction h using Submodule.span_induction with
  | mem f m => obtain ⟨x,y,s,t,p,rfl⟩ := m; exact k _ _ _ _ p
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [map_smul]; exact Submodule.smul_mem _ c i

#print axioms span_iff
#print axioms onMono_apply
end
end Harborth.ThreeOdd47.Slot
