import TwoEven47Unique
namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Module Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

abbrev First (v : Vec k n t Z) (r : A k) (i : Right k n t) :=
  ∑ j, coeff B l y b r i j * (v (.inl j)).eval (l r)

theorem relQ (v : Vec k n t Z) (hv : v ∈ Qspace B l y b l t)
    (r : A k) (i : Fin k) (g : Fin k) (hg : g.val = i.val+1) (e : Fin (n-t)) :
    First B l y b v r (g,e) + l r * First B l y b v r (i,e) =
      (v (.inr (g,e))).eval (l r) + l r * (v (.inr (i,e))).eval (l r) := by
  have h := (mem_Q B l y b r _).mp ((mem_space.mp hv).2 r)
  have w : diff B l y b r (ev (l r) v) (g,e) =
      l r * diff B l y b r (ev (l r) v) (i,e) := by
    rw [h (g,e),h (i,e)]
    simp only [hg,pow_succ]
    ring
  apply CharTwo.add_eq_zero.mp
  have eq := CharTwo.add_eq_zero.mpr w
  simp only [diff,mul_add,ev_apply] at eq
  unfold First
  exact Eq.trans (by ac_rfl) eq

theorem low_mu (hk : 0 < k) (hl : Function.Injective l) {f : Z[X]} (hf : f.degree < ↑(k-1))
    (i : ℕ) (hi : i ≤ k) : ∑ r, weight l r * l r ^ i * f.eval (l r) = 0 := by
  apply (scalar_test hl _ (h:=k-1) (by simp only [A,Fintype.card_fin]; omega)).mpr _
    i (by simp only [A,Fintype.card_fin]; omega)
  refine ⟨f,⟨hf,fun _ => rfl⟩,?_⟩
  intro g hg
  apply eq_of_degrees_lt_of_eval_index_eq univ hl.injOn
  · exact lt_of_lt_of_le hg.1 (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
  · exact lt_of_lt_of_le hf (by rw [card_univ,Fintype.card_fin];norm_cast;omega)
  exact fun r _ => hg.2 r

theorem weightedQ (hl : Function.Injective l) (v : Vec k n t Z)
    (hv : v ∈ Qspace B l y b l t) (i : Fin k) (g : Fin k) (hg : g.val = i.val+1)
    (e : Fin (n-t)) (h : Fin k) :
    ∑ r, weight l r * l r ^ h.val *
      (First B l y b v r (g,e) + l r * First B l y b v r (i,e)) = 0 := by
  have m := mem_box.mp (mem_space.mp hv).1
  have h₁ := low_mu l (by omega) hl (m (.inr (g,e))) h.val h.isLt.le
  have h₂ := low_mu l (by omega) hl (m (.inr (i,e))) (h.val+1) h.isLt
  simp_rw [relQ B l y b v hv _ i g hg e]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [pow_succ];ring

#print axioms weightedQ
end
end Harborth.TwoEven47.TraceSystem
