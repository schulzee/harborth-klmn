import ThreeOdd47FirstInduction

/-! R96 (3.2), inside the ambient polynomial ring. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
open Harborth.Even47 (weight F)
open Harborth.Even47.Ordered (weight_nonzero)
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {f g : Poly a b}

theorem col_adj (G : B1 a b 1) :
    col G + (fun p q => col G q p) = deltaY + diagK := by
  funext p q
  by_cases h : p.2 = q.2
  · by_cases k : p.1 = q.1
    · obtain rfl := Prod.ext k h
      simp [col,deltaY,diagK,CharTwo.add_self_eq_zero]
    have n := ne_of_apply_ne Prod.fst k
    have u := G.adj (.inl p) (.inl q) (by simp [n]) (by
      simp [Harborth.Upper.Separate,Harborth.Upper.ends,h])
    simp [col,rect,Mixed.entry,h,k,Ne.symm k,n,deltaY,diagK,← map_add,u]
  · simp [col,h,Ne.symm h,deltaY,diagK,ne_of_apply_ne Prod.snd h]

theorem col_rho (G : B1 a b 1) (f : Poly a b) :
    fold (col G) (rho f) = fold (fun p q => col G q p) f := by
  rw [fold_rev (col G) f]
  have e (u : Poly a b) : fold (col G) (py 0 u) = fold (col G) u := by
    simpa using col_py G u 1
  rw [← e,← e (rev f),py_rev]
  have h : py 0 (rho f) = rho (py 0 f) := by
    induction f using by_mono with
    | h => rw [rho_mono]; simp only [py,onMono_apply,rho_mono]
    | z => simp
    | add _ _ i j => simp only [map_add,i,j]
    | scale _ _ i => simp only [map_smul,i]
  rw [h]

def small (a : ℕ) : Pred := fun x _ s _ => x+s < 4*a

theorem col_sum (G : B1 a b 1) (h : f ∈ span a b (small a)) :
    fold (col G) f + fold (col G) (rho f) = fold diagK f := by
  have z : fold deltaY f = 0 := by
    apply fold_span h
    intro x y s t m
    unfold small at m
    by_cases k : x < 2*a
    · exact freeX _ k (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  rw [col_rho,← fold_add,col_adj,fold_add,z,zero_add]

theorem col_symm (G : B1 a b 1) (h : f*g ∈ span a b (small a))
    (d : xi ∣ f) (s : rho f = f) :
    fold (col G) (f*g) = fold (col G) (f*rho g) := by
  have u := col_sum G h
  rw [map_mul rho,s,Slot.diag_zero (dvd_mul_of_dvd_left d _),CharTwo.add_eq_zero] at u
  exact u

theorem powers {k : Type} [Field k] [CharP k 2] {n : ℕ} {z : O n → k}
    (hz : Function.Injective z) (u : O n → k)
    (h : ∀ i ≤ 2*n, ∑ q, z q^i * u q = 0) : ∀ q, u q = 0 := by
  have v := (Even47.scalar_test hz (fun q => u q / weight z q) (h:=0) (by omega)).mp
    (by
      intro i hi
      rw [← h i (by simpa [O] using hi)]
      apply sum_congr rfl
      intro q _
      have := weight_nonzero hz q
      field_simp)
  obtain ⟨P,⟨d,e⟩,_⟩ := v
  have eq : P = 0 := by
    apply Polynomial.degree_eq_bot.mp
    simpa using d
  intro q
  have m := e q
  rw [eq,Polynomial.eval_zero,eq_comm,div_eq_zero_iff] at m
  exact m.resolve_right (weight_nonzero hz q)

theorem col_extend (G : B1 a b 1) (f : Poly a b)
    (h : ∀ i ≤ 2*b, fold (col G) (f * mono 0 i 0 0) = 0)
    (j : ℕ) : fold (col G) (f * mono 0 j 0 0) = 0 := by
  let u (q : O b) := ∑ p : O a, ∑ r : Grid a b,
    wt (p,q) * wt r * col G (p,q) r * atPair (p,q) r f
  have v (i : ℕ) : fold (col G) (f * mono 0 i 0 0) = ∑ q, y q^i * u q := by
    rw [fold_apply,Fintype.sum_prod_type,sum_comm]
    simp only [u,mul_sum,at_mul,at_mono,pow_zero,one_mul,mul_one]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    ring
  have z := powers yin u (by intro i hi; rw [← v,h i hi])
  simp [v,z]

#print axioms col_sum
#print axioms col_extend
end
end Harborth.ThreeOdd47.Slot.First
