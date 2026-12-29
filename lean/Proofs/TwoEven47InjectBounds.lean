import TwoEven47InjectReflected
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem deg_px (H : Core G S J) (hx : xi ∣ J) (i : ℕ) : degreeOf 3 (px 0 (S.r i)) ≤ b-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hx
    have k := congrArg (px 0) hg
    rw [px_xi] at k
    have u : px 0 (J + S.r 0) ∈ span a b (fun _ _ _ t => t<b) := by
      apply span_map (px 0) (other H)
      rintro x y s t ⟨d,k⟩
      rw [px,onMono_apply]; exact mono_mem (by omega)
    rw [map_add,k,zero_add] at u
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : px 0 (S.r (i+1)) = 0
    · simp [z]
    have k : px 0 (S.e i) ∈ span a b (fun _ _ _ t => t ≤ b) := by
      apply span_map (px 0) (H.size i)
      intro x y s t h
      rw [px,onMono_apply]; exact mono_mem (by unfold dim at h; omega)
    have l : degreeOf 3 (px 0 (S.r i) + px 0 (S.e i)) ≤ b :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [S.recurs i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,px_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      mul_comm (X 0),degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

theorem deg_py (H : Core G S J) (hy : eta ∣ J) (i : ℕ) : degreeOf 2 (py 0 (S.r i)) ≤ a-1 := by
  induction i with
  | zero =>
    obtain ⟨g,hg⟩ := hy
    have k := congrArg (py 0) hg
    rw [py_eta] at k
    have u : py 0 (J + S.r 0) ∈ span a b (fun _ _ s _ => s<a) := by
      apply span_map (py 0) (other H)
      rintro x y s t ⟨d,k⟩
      rw [py,onMono_apply]; exact mono_mem (by omega)
    rw [map_add,k,zero_add] at u
    exact degreeOf_le_iff.mpr fun m hm => Nat.le_sub_one_of_lt (span_iff.mp u m hm)
  | succ i ih =>
    by_cases z : py 0 (S.r (i+1)) = 0
    · simp [z]
    have k : py 0 (S.e i) ∈ span a b (fun _ _ s _ => s ≤ a) := by
      apply span_map (py 0) (H.size i)
      intro x y s t h
      rw [py,onMono_apply]; exact mono_mem (by unfold dim at h; omega)
    have l : degreeOf 2 (py 0 (S.r i) + py 0 (S.e i)) ≤ a :=
      (degreeOf_add_le _ _ _).trans (max_le (by omega) (degreeOf_le_iff.mpr (span_iff.mp k)))
    rw [S.recurs i,map_add,add_right_comm,CharTwo.add_self_eq_zero,zero_add,py_v,
      degreeOf_mul_eq (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) z,
      degreeOf_mul_X_of_ne _ (by decide),degreeOf_X_self] at l
    omega

#print axioms deg_px
#print axioms deg_py
theorem low_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Core G S J)
    (hx : xi ∣ J) (hy : eta ∣ J) (i : ℕ) :
    low (S.r i) ∈ span a b (dim a b i) := by
  have p : px 0 (S.r i) ∈ span a b (fun x y s _ => s = 0 ∧
      x+i+1 < 2*a ∧ i < a ∧ y+i < b) := by
    apply span_map (px 0) (r_mem H.toRegular i)
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; obtain ⟨d,h⟩ := h; omega
  have p' : px 0 (S.r i) ∈ span a b (fun _ _ _ t => t ≤ b-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_px H hx i))
  have q : py 0 (S.r i) ∈ span a b (fun x y s t => t = 0 ∧
      y+i+1 < 2*b ∧ i < b ∧ x+i < a ∧ x+s+i+1 < 2*a) := by
    apply span_map (py 0) (r_mem H.toRegular i)
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; obtain ⟨d,h⟩ := h; omega
  have q' : py 0 (S.r i) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H hy i))
  have q₂ : py (b-1) (S.r i) ∈ span a b (fun x y s t =>
      dim a b i x y s t ∧ x+s+i+1 < 2*a) := by
    rw [← py_base]
    apply span_map _ (span_both q q')
    intro x y s t h
    rw [py,onMono_apply]; apply mono_mem; unfold dim; omega
  unfold low
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (span_mono (fun _ _ _ _ h => h.1) q₂)) ?_
  · rw [← px_base]
    apply span_map _ (span_both p p')
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold dim; omega
  · apply span_map _ q₂
    intro x y s t h
    rw [px,onMono_apply]; apply mono_mem; unfold dim at *; omega

theorem ordinary_test (H : Regular G S)
    (hX : PositiveX G S) (hY : PositiveY G S)
    (i : ℕ) : ∀ f ∈ span a b (ordinary a b i), M G (S.r i * f) = 0 := by
  induction i using backwards S with
  | z i hz => simp [hz]
  | step i ih =>
    intro f hf
    rw [S.recurs i,add_mul,map_add,free_target G (span_mul (H.size i) hf
      (by unfold ordinary dim; intros; omega)),zero_add]
    refine span_test hf ?_
    intro x y s t p
    unfold ordinary at p
    have h := ih (mono (x+1) (y+1) s t) (mono_mem (by unfold ordinary; omega))
    have k := hX (i+1) x y s (t+1) (by unfold box; omega)
    have l := hY (i+1) (x+1) y s t (by unfold box; omega)
    have id : v * S.r (i+1) * mono x y s t =
        S.r (i+1) * mono (x+1) (y+1) s t +
        xi * S.r (i+1) * mono x y s (t+1) +
        eta * S.r (i+1) * mono (x+1) y s t := by
      simp only [v,mono,xi,eta,pow_succ]
      ring_nf
      simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
    rw [id,map_add,map_add,h,k,l,add_zero,add_zero]

#print axioms ordinary_test

#print axioms low_mem
end
end Harborth.TwoEven47.Inject
