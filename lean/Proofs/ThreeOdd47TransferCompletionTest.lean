import ThreeOdd47TransferCompletionHalf

/-! Independence of the split of the y powers in R96 Step 3. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def full (a b : ℕ) : Pred := fun x y s t => x≤a ∧ y≤b ∧ s≤a ∧ t≤b

theorem full_alt (m : f ∈ span a b (full a b)) : alt f ∈ span a b (full a b) := by
  refine Submodule.add_mem _ m ?_
  apply span_map rho.toLinearMap m
  intro x y s t h
  change rho (mono x y s t) ∈ _
  rw [rho_mono]; exact mono_mem ⟨h.2.2.1,h.2.1,h.1,h.2.2.2⟩

theorem split_dvd (f : Poly a b) : wz ∣ alt (py b f) + alt f := by
  have h : px (a-1) (alt (py b f) + alt f) = 0 := by
    rw [← px_base]
    simp only [alt,map_add,px_rho,CharTwo.add_self_eq_zero,map_zero]
  have k : py (b-1) (alt (py b f) + alt f) = 0 := by
    rw [← py_base]
    simp only [alt,map_add,py_rho,py_bar,CharTwo.add_self_eq_zero,map_zero]
  have z := divisible (alt (py b f) + alt f)
  rwa [low,h,k,map_zero,add_zero,add_zero,add_zero] at z

theorem total_free (H : Lift G S ∨ Central G S) (r : ℕ)
    (m : f ∈ span a b (full a b)) (hd : wz ∣ f) : M G (totalX S r * f) = 0 := by
  obtain ⟨q,rfl⟩ := hd
  have e : q ∈ central a b := by
    apply span_iff.mpr
    intro n hn
    exact ⟨quotient_bound m n hn 0 a (fun _ u => u.1),
      quotient_bound m n hn 1 b (fun _ u => u.2.1),
      quotient_bound m n hn 2 a (fun _ u => u.2.2.1),
      quotient_bound m n hn 3 b (fun _ u => u.2.2.2)⟩
  have k (l : ℕ) : M G (mono (l-r) l 0 0 * S.r l * (wz*q)) = 0 := by
    rw [show mono (l-r) l 0 0 * S.r l * (wz*q) =
      wz * S.r l * (mono (l-r) l 0 0 * q) by ac_rfl]
    apply basic H
    apply shift_mem e
    unfold ordinary; intros; omega
  by_cases z : r = 0
  · simpa [z,totalX,mono,System.r] using k 0
  simp only [totalX,shift,if_neg z,← sum_add_distrib,← nsmul_add,← mul_add,sum_mul,
    map_sum,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l _ => ?_
  rw [← System.r,k,nsmul_zero]

theorem split_read (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (totalX S r * alt (py b (totalD S i))) = M G (totalX S r * alt (totalD S i)) := by
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add]
  apply total_free H _ _ (split_dvd _)
  exact Submodule.add_mem _ (full_alt (span_mono (by unfold outer full; intros; omega)
    (d_outer H i))) (full_alt (span_mono (by unfold full; intros; omega) (D_mem H i)))

theorem patch_move (m : Move H) (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (totalX S r * patch H i) = M G (xi * totalX S (r+1) * patch H i) := by
  have k := m r _ (span_mono (by
    intro x y s t e
    unfold inner at e
    exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,fun no => by
      have := e.2.2.2.2 no; omega⟩)
    (lower_mem (patch_mem (H:=H) (i:=i) h)))
  rw [← alt,patch_alt hs hd] at k
  exact k

#print axioms split_read
#print axioms patch_move

end
end Harborth.ThreeOdd47.Slot.First
