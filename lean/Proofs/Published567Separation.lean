import UpperGeneric

/-! §2. Plane separation in a square. A nonvanishing displacement on
the parameter square would have a continuous complex square root.
The signs of its components cannot agree around the boundary. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section

private lemma endpoint_pos {f : unitInterval → ℝ} (h : Continuous f) (nz : ∀ t, f t ≠ 0) :
    0 < f 0 * f 1 := by
  rcases (nz 0).lt_or_gt with a|a <;> rcases (nz 1).lt_or_gt with b|b
  · exact mul_pos_of_neg_of_neg a b
  · obtain ⟨x,_,eq⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
      h.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨a.le,b.le⟩)
    exact (nz x eq).elim
  · obtain ⟨x,_,eq⟩ := intermediate_value_Icc' (show (0 : unitInterval) ≤ 1 from zero_le_one)
      h.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨b.le,a.le⟩)
    exact (nz x eq).elim
  · exact mul_pos a b

private lemma root {g : unitInterval × unitInterval → ℂ}
    (cg : Continuous g) (nz : ∀ x, g x ≠ 0) :
    ∃ f : unitInterval × unitInterval → ℂ, Continuous f ∧ ∀ x, f x ^ 2 = g x := by
  let p : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have cp : Continuous p := continuous_projIcc
  let G : Point → ℂ := fun x => g (p x.1,p x.2)
  have cG : Continuous G := cg.comp ((cp.comp continuous_fst).prodMk (cp.comp continuous_snd))
  have sc : IsSimplyConnected (Set.univ : Set Point) := by
    let : ContractibleSpace (Set.univ : Set Point) :=
      (convex_univ (𝕜 := ℝ)).contractibleSpace Set.univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨F,hF,eq⟩ := Complex.exists_continuousOn_pow_eq sc isOpen_univ cG.continuousOn
    (by rintro ⟨x,_,e⟩; exact nz _ e) (show (2 : ℕ) ≠ 0 by decide)
  refine ⟨fun x => F (x.1,x.2), (continuousOn_univ.mp hF).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)),?_⟩
  intro x
  simpa only [G,p,Set.projIcc_val] using eq (x.1,x.2)

theorem square_zero {g : unitInterval × unitInterval → ℂ} (cg : Continuous g)
    (left : ∀ t, (g (0,t)).re < 0) (right : ∀ t, 0 < (g (1,t)).re)
    (bottom : ∀ t, 0 < (g (t,0)).im) (top : ∀ t, (g (t,1)).im < 0) :
    ∃ x, g x = 0 := by
  by_contra! nz
  obtain ⟨f,cf,sq⟩ := root cg nz
  let a := fun x => (f x).re
  let b := fun x => (f x).im
  have ca : Continuous a := Complex.continuous_re.comp cf
  have cb : Continuous b := Complex.continuous_im.comp cf
  have re (x) : (g x).re = a x * a x - b x * b x := by rw [←sq,pow_two]; rfl
  have im (x) : (g x).im = 2 * (a x * b x) := by
    rw [←sq,pow_two,Complex.mul_im]; unfold a b; ring
  have L := endpoint_pos (f := fun t => b (0,t)) (by fun_prop) (by
    intro t ht; have := left t; rw [re,ht] at this; nlinarith [sq_nonneg (a (0,t))])
  have R := endpoint_pos (f := fun t => a (1,t)) (by fun_prop) (by
    intro t ht; have := right t; rw [re,ht] at this; nlinarith [sq_nonneg (b (1,t))])
  have B := endpoint_pos (f := fun t => a (t,0)) (by fun_prop) (by
    intro t ht; have := bottom t; rw [im,ht] at this; linarith)
  have T := endpoint_pos (f := fun t => a (t,1)) (by fun_prop) (by
    intro t ht; have := top t; rw [im,ht] at this; linarith)
  have p : 0 < a (0,0) * b (0,0) := by have := bottom 0; rw [im] at this; linarith
  have n : a (0,1) * b (0,1) < 0 := by have := top 0; rw [im] at this; linarith
  have bad := mul_neg_of_neg_of_pos n (mul_pos p (mul_pos L (mul_pos R (mul_pos B T))))
  exact bad.not_ge (by
    convert sq_nonneg (a (0,0)*a (0,1)*a (1,0)*a (1,1)*b (0,0)*b (0,1)) using 1; ring)

/-- The horizontal path joins the left and right sides. The vertical
path joins the bottom and top sides. The inequalities require only
that each path stays strictly between the opposite pair of sides. -/
theorem paths_meet {p q : unitInterval → Point} (cp : Continuous p) (cq : Continuous q)
    (h : ∀ t, (p 0).1 < (q t).1 ∧ (q t).1 < (p 1).1)
    (v : ∀ t, (q 0).2 < (p t).2 ∧ (p t).2 < (q 1).2) :
    ∃ x, x ∈ Set.range p ∩ Set.range q := by
  let g : unitInterval × unitInterval → ℂ := fun z =>
    ⟨(p z.1).1 - (q z.2).1,(p z.1).2 - (q z.2).2⟩
  have cg : Continuous g := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun z : unitInterval × unitInterval =>
      ((p z.1).1 - (q z.2).1,(p z.1).2 - (q z.2).2)) by fun_prop)
  obtain ⟨⟨s,t⟩,eq⟩ := square_zero cg (fun u => sub_neg.mpr (h u).1)
    (fun u => sub_pos.mpr (h u).2) (fun u => sub_pos.mpr (v u).1)
    (fun u => sub_neg.mpr (v u).2)
  refine ⟨p s,⟨s,rfl⟩,t,Eq.symm (Prod.ext ?_ ?_)⟩
  · exact sub_eq_zero.mp (congrArg Complex.re eq)
  · exact sub_eq_zero.mp (congrArg Complex.im eq)

#print axioms square_zero
#print axioms paths_meet
end
end Harborth.Arc.Disks
