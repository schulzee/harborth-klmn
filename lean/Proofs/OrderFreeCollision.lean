import OrderFreeB1
/-! The specialization inequality of #123, Proposition 2(c).
A regular expression is recorded by a numerator and a denominator whose
image is nonzero. The target and source may be subfields of one ambient field. -/
namespace Harborth.OrderFree.Collision
open Finset Module MvPolynomial
noncomputable section
variable {K ι : Type} [Field K] [Algebra (ZMod 2) K] {u v : ι → K}

def Spec (u v : ι → K) (a b : K) : Prop :=
  ∃ p q : MvPolynomial ι (ZMod 2), aeval u q ≠ 0 ∧ aeval v q ≠ 0 ∧
    a = aeval u p / aeval u q ∧ b = aeval v p / aeval v q

namespace Spec
variable {a b c d : K}

theorem ofPoly (p : MvPolynomial ι (ZMod 2)) : Spec u v (aeval u p) (aeval v p) := by
  exact ⟨p,1,by simp⟩

theorem node (i : ι) : Spec u v (u i) (v i) := by
  simpa using ofPoly (u:=u) (v:=v) (X i)
theorem zero : Spec u v 0 0 := by simpa using ofPoly (u:=u) (v:=v) 0
theorem one : Spec u v 1 1 := by simpa using ofPoly (u:=u) (v:=v) 1
theorem int (z : ℤ) : Spec u v z z := by simpa using ofPoly (u:=u) (v:=v) (z : MvPolynomial ι (ZMod 2))

theorem add (h : Spec u v a b) (k : Spec u v c d) : Spec u v (a+c) (b+d) := by
  obtain ⟨p,q,hq,kq,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,ks,rfl,rfl⟩ := k
  refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,
    by rw [map_mul]; exact mul_ne_zero kq ks,?_,?_⟩
  all_goals simp only [map_mul,map_add]; field_simp

theorem mul (h : Spec u v a b) (k : Spec u v c d) : Spec u v (a*c) (b*d) := by
  obtain ⟨p,q,hq,kq,rfl,rfl⟩ := h
  obtain ⟨r,s,hs,ks,rfl,rfl⟩ := k
  exact ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,
    by rw [map_mul]; exact mul_ne_zero kq ks,by simp [div_mul_div_comm],by simp [div_mul_div_comm]⟩

theorem sub (h : Spec u v a b) (k : Spec u v c d) : Spec u v (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add ((int (-1)).mul k)

theorem pow (h : Spec u v a b) (n : ℕ) : Spec u v (a^n) (b^n) := by
  induction n with
  | zero => simpa using (one (u:=u) (v:=v))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem ne (h : Spec u v a b) (hu : AlgebraicIndependent (ZMod 2) u) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨p,q,hq,kq,rfl,rfl⟩ := h
  refine div_ne_zero ?_ hq
  intro he
  have hp : p = 0 := hu (show aeval u p = aeval u 0 by rw [map_zero]; exact he)
  exact hb (by simp [hp])

theorem inv (h : Spec u v a b) (hu : AlgebraicIndependent (ZMod 2) u) (hb : b ≠ 0) :
    Spec u v a⁻¹ b⁻¹ := by
  have ha := h.ne hu hb
  obtain ⟨p,q,hq,kq,rfl,rfl⟩ := h
  exact ⟨q,p,fun hp => ha (by rw [hp,zero_div]),fun hp => hb (by rw [hp,zero_div]),
    inv_div ..,inv_div ..⟩

variable {I : Type} {x y : I → K}
theorem sum (s : Finset I) (h : ∀ i ∈ s, Spec u v (x i) (y i)) :
    Spec u v (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (u:=u) (v:=v))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (s : Finset I) (h : ∀ i ∈ s, Spec u v (x i) (y i)) :
    Spec u v (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (u:=u) (v:=v))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem det [Fintype I] [DecidableEq I] {A B : Matrix I I K}
    (h : ∀ i j, Spec u v (A i j) (B i j)) : Spec u v A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact sum _ fun _ _ => (int _).mul (prod _ fun _ _ => h _ _)

end Spec
variable {I J : Type} [Fintype I] [Fintype J]

theorem rank_le (hu : AlgebraicIndependent (ZMod 2) u) {A B : Matrix I J K}
    (h : ∀ i j, Spec u v (A i j) (B i j)) : B.rank ≤ A.rank := by
  classical
  obtain ⟨C,c,hc,sc,lc⟩ := exists_linearIndependent' K B.col
  let := Fintype.ofInjective c hc
  let T := B.submatrix id c
  have t : T.rank = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
    exact congrArg (fun S : Submodule K (I → K) => finrank K S) sc
  have ct : Fintype.card C = T.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact linearIndependent_iff_card_eq_finrank_span.mp lc
  obtain ⟨R,r,hr,sr,lr⟩ := exists_linearIndependent' K T.row
  let := Fintype.ofInjective r hr
  have rt : Fintype.card R = T.rank := by
    rw [Matrix.rank_eq_finrank_span_row,← sr]
    exact linearIndependent_iff_card_eq_finrank_span.mp lr
  let e := Fintype.equivOfCardEq (ct.trans rt.symm)
  have l : LinearIndependent K (B.submatrix (r ∘ e) c).row := lr.comp e e.injective
  have nd := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp l)).ne_zero
  have nd' : (A.submatrix (r ∘ e) c).det ≠ 0 :=
    (Spec.det (A:=A.submatrix (r ∘ e) c) (B:=B.submatrix (r ∘ e) c)
      fun i j => h _ _).ne hu nd
  rw [← t,← ct,← Matrix.rank_of_det_ne_zero nd']
  exact Matrix.rank_submatrix_le .. 

theorem ker_le [DecidableEq J] (hu : AlgebraicIndependent (ZMod 2) u)
    (A B : (J → K) →ₗ[K] I → K)
    (h : ∀ i j, Spec u v (A (Pi.single j 1) i) (B (Pi.single j 1) i)) :
    finrank K (LinearMap.ker A) ≤ finrank K (LinearMap.ker B) := by
  have r := rank_le (A:=LinearMap.toMatrix' A) (B:=LinearMap.toMatrix' B) (v:=v) hu h
  have eq (X : (J → K) →ₗ[K] I → K) :
      (LinearMap.toMatrix' X).rank = finrank K (LinearMap.range X) :=
    congrArg (fun L : (J → K) →ₗ[K] I → K => finrank K (LinearMap.range L))
      ((LinearMap.toMatrix').symm_apply_apply X)
  rw [eq,eq] at r
  have a := A.finrank_range_add_finrank_ker
  have b := B.finrank_range_add_finrank_ker
  omega
#print axioms ker_le
end
end Harborth.OrderFree.Collision
