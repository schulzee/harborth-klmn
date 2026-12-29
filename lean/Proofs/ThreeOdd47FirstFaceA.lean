import ThreeOdd47FirstResidue
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def diff (G : B1 a b 1) (T : Tail a b) (r : ℕ) (f : Poly a b) :=
  M G (shift T r * sym f) + M G (xi * shift T (r+1) * (f + rev f))

theorem diff_add (G : B1 a b 1) (T : Tail a b) (r : ℕ) (f g : Poly a b) :
    diff G T r (f+g) = diff G T r f + diff G T r g := by
  simp only [diff,sym,rev,map_add,mul_add]; ac_rfl

theorem diff_scale (G : B1 a b 1) (T : Tail a b) (r : ℕ) (c : K a b) (f : Poly a b) :
    diff G T r (c • f) = c • diff G T r f := by
  simp only [diff,sym,rev,map_smul,← smul_add,mul_smul_comm]

theorem basic_A (H : Lift G S ∨ Central G S) (r : ℕ) : Basic G (shift S.A r) := by
  have z (l k : ℕ) (e : k ≤ l) : Basic G (mono k l 0 0 * S.A.r l) := by
    intro x y s t hx hy hs ht
    rw [show wz * (mono k l 0 0 * S.A.r l) * mono x y s t =
        wz * S.A.r l * (mono k l 0 0 * mono x y s t) by ac_rfl,mono_mul]
    rcases H with L|C
    · exact L.vanA _ _ (mono_mem (by unfold testA; omega))
    · exact C.vanA _ _ (mono_mem (by omega))
  intro x y s t hx hy hs ht
  by_cases m : r=0
  · simpa [m,mono] using z 0 0 le_rfl x y s t hx hy hs ht
  simp only [shift,if_neg m,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  exact sum_eq_zero fun l _ => by rw [z l _ (by omega) x y s t hx hy hs ht,nsmul_zero]

theorem basic_remove (h : Basic G g) (k : f ∈ span a b (rectB a b a b)) (d : wz ∣ f) :
    M G (g*f) = 0 := by
  obtain ⟨w,p,rfl⟩ := remove k d
  rw [mul_left_comm,← mul_assoc]
  exact span_test p (fun x y s t e => h x y s t e.1 e.2.1 e.2.2.1 e.2.2.2)

def permitted (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x≤a ∧ s≤a ∧ y≤b ∧ t≤b ∧ (y+t=2*b → x<a ∧ s<a) ∧
  (¬ Lift G S → x<a ∧ s<a ∧ y+t<2*b)

set_option maxHeartbeats 900000 in
theorem diff_A_one (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y s t : ℕ} (k : permitted G S x y s t) (r : ℕ) :
    diff G S.A r (mono x y s t) = 0 := by
  let z := min t (b-1)
  let w := y+t-z
  let B : Poly a b := mono x y s t
  let C : Poly a b := mono x w s z
  unfold permitted at k
  have h : py 0 B = py 0 C := by
    simp only [B,C,py,onMono_apply,show w+z=y+t by unfold w z; omega]
  have h₀ : B ∈ span a b (rectB a b a b) := mono_mem (by unfold rectB; omega)
  have h₁ : C ∈ span a b (rectB a (b+1) a (b-1)) :=
    mono_mem (by unfold rectB w z; omega)
  have e : M G (shift S.A r * sym B) = M G (shift S.A r * sym C) := by
    apply CharTwo.add_eq_zero.mp
    rw [← map_add,← mul_add]
    by_cases L : Lift G S
    · exact test_shift_A (Submodule.add_mem _ (sym_mem (span_mono (by unfold rectB; intros; omega) h₀))
        (sym_mem (span_mono (by unfold rectB; intros; omega) h₁))) (sym_restrict h) L r
    · exact basic_remove (basic_A H r) (Submodule.add_mem _ (sym_mem h₀)
        (sym_mem (mono_mem (by unfold rectB w z; have := k.2.2.2.2.2 L; omega)))) (sym_restrict h)
  have d : M G (coeffs S.A r * sym C) = 0 :=
    free_target G (span_mul (coeffA_mem H r) (sym_mem h₁) (by unfold faceA rectB; intros; omega))
  have q : M G (next S.A r * residue B C) = 0 := by
    by_cases L : Lift G S
    · by_cases top : y+t=2*b
      · have p := k.2.2.2.2.1 top
        have m : B ∈ span a b (rectB (a-1) b (a-1) b) := mono_mem (by unfold rectB; omega)
        have n : C ∈ span a b (rectB (a-1) (b+1) (a-1) (b-1)) :=
          mono_mem (by unfold rectB w z; omega)
        exact test_next L.vanA (residue_mem m n (by omega) (by omega)) (residue_dvd h)
          (by unfold testA; intros; omega)
      have n : C ∈ span a b (rectB a b a (b-1)) := mono_mem (by unfold rectB w z; omega)
      exact test_next L.vanA (residue_mem h₀ n (by omega) (by omega)) (residue_dvd h)
        (by unfold testA; intros; omega)
    · have p := k.2.2.2.2.2 L
      have m : B ∈ span a b (rectB (a-1) b (a-1) b) := mono_mem (by unfold rectB; omega)
      have n : C ∈ span a b (rectB (a-1) b (a-1) (b-1)) := mono_mem (by unfold rectB w z; omega)
      exact test_next (H.resolve_left L).vanA (residue_mem m n (by omega) (by omega))
        (residue_dvd h) (by intros; omega)
  rw [diff,e,eval_step (stopA H),d,q,zero_add]

theorem diff_A (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (k : f ∈ span a b (permitted G S)) (r : ℕ) : diff G S.A r f = 0 := by
  induction k using Submodule.span_induction with
  | mem f m => obtain ⟨_,_,_,_,p,rfl⟩ := m; exact diff_A_one H ha hb p r
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [diff_add,i,l,add_zero]
  | smul _ _ _ i => rw [diff_scale,i,smul_zero]

#print axioms diff_A
end
end Harborth.ThreeOdd47.Slot.First
