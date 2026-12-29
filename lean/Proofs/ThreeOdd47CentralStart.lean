import ThreeOdd47StartSwap
namespace Harborth.ThreeOdd47.Slot
open MvPolynomial Finset First
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {f c : Poly a b}

theorem directed_next (hf : Next G f) : f ∈ directed a b := by
  obtain ⟨S,hs,c,hc,_,rfl⟩ := hf
  rw [System.J,System.r,nilB hs,add_zero]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact span_mono (by unfold tailC; intros; omega) (boundC hs 0)
    · exact span_rev (boundC hs 0) (by unfold tailC; intros; omega)
  exact span_mono (by intros; omega) hc

theorem basic_add {g : Poly a b} (hf : Basic G f) (hg : Basic G g) : Basic G (f+g) := by
  intro x y s t hx hy hs ht
  rw [mul_add,add_mul,map_add,hf x y s t hx hy hs ht,hg x y s t hx hy hs ht,add_zero]

theorem basic_reversed (hs : Central G S) : Basic G (rev (S.A.r 0)) := by
  intro x y s t hx hy hs' ht
  rw [mul_assoc]
  apply pre_free
  rw [mul_comm (rev (S.A.r 0))]
  have r := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundC hs 0)
    (by unfold tailC; intros; omega)
  exact mono_span x y s t r (by intros; omega)

theorem basic_next (hf : Next G f) : Basic G f := by
  obtain ⟨S,hs,c,hc,_,rfl⟩ := hf
  rw [System.J,System.r,nilB hs,add_zero]
  apply basic_add
  · apply basic_add _ (basic_reversed hs)
    exact fun x y s t hx hy h ht => hs.vanA 0 _ (mono_mem ⟨hx,hy,h,ht⟩)
  exact fun x y s t _ _ h ht => central_prod hc (mono_mem ⟨h,ht⟩)

theorem diag_next_square (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0) :
    fold diagK (mono 1 1 0 0 * f^2) = M G (xi * (mono 0 1 0 0 * f^2 + mono 0 0 0 1 * f^2)) := by
  have eq := (diag_R G (directed_next hf) hz).symm.trans (diag_mask G (directed_next hf))
  rw [hr] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · rw [fold_diag]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [pow_two f,at_mul,at_mul,at_mono]
    ring
  congr 1
  simp [xi,wz,mono]; ring

theorem diag_moments (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0)
    (e g h i : ℕ) (he : e ≤ a) (hg : g ≤ a) (hh : h ≤ b) (hi : i ≤ b) :
    fold diagK (mono e i g h * f) = 0 := by
  have hd : Binary (diagK (a:=a) (b:=b)) := by
    intro p q; unfold diagK; split <;> simp
  obtain ⟨V⟩ := mkOp a b he hg hh hi
  have x := V.fold_atom hd f false false
  change V.act (fold diagK (mono 1 1 0 0 * f^2)) = (fold diagK (mono e i g h * f))^2 at x
  rw [diag_next_square hf hr hz,V.right,exchange (basic_next hf) he hg hh hi,
    CharTwo.add_self_eq_zero,mul_zero,map_zero,zero_pow (by decide)] at x
  exact sq_eq_zero_iff.mp x.symm

#print axioms diag_moments
end
end Harborth.ThreeOdd47.Slot
