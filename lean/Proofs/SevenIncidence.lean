import SpokeNoPoleWitness
import SpokeExtractTable
import ResidueDoubleFactor

/-! Interpolate the residual polynomial after removing the seven row roots
and the diagonal. At d ≤ 4 the eight roots already force zero. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {d : ℕ} {G : Grid K 7 (2*d)} {f : K → K → K}

def roots (G : Grid K 7 (2*d)) (r : K) := ∏ i, (r + G.s i)

omit [Field K] in
private lemma combined {I J : Type} {u : I → K} {v : J → K}
    (hu : Function.Injective u) (hv : Function.Injective v) (h : ∀ i j, u i ≠ v j) :
    Function.Injective (Sum.elim u v) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (hu e)
  · exact (h i j e).elim
  · exact (h j i e.symm).elim
  · exact congrArg Sum.inr (hv e)

lemma low (hd : 0 < d) (small : d ≤ 4)
    (left : ∀ x, Deg (d+3) (fun r => f r x)) (right : ∀ r, Deg (d-3) (f r))
    (hs : ∀ i x, f (G.s i) x = 0) (ht : ∀ i, f (G.t i) (G.t i) = 0) (r x : K) :
    f r x = 0 := by
  refine (right r).zero G.ht (by simp; omega) (fun i => ?_) x
  have hv : Function.Injective (fun _ : Unit => G.t i) := Function.injective_of_subsingleton _
  refine (left (G.t i)).zero (combined G.hs hv (fun j _ => G.diff j i)) (by simp; omega) ?_ r
  rintro (j|_)
  · exact hs j _
  · exact ht i

variable [CharP K 2]

lemma roots_ne {u : K} (hu : u ∉ Set.range G.s) : roots G u ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr fun e => hu ⟨i,e.symm⟩

private lemma quotient {u : K} (hu : u ∉ Set.range G.s)
    (right : Deg (d-3) (f u)) (diag : f u u = 0) :
    ∃ b : K → K, Deg (d-4) b ∧ ∀ x, f u x = roots G u * (u+x) * b x := by
  obtain ⟨p,hp,ep⟩ := right
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr (show p.IsRoot u from (ep u).trans diag)
  have hq : q.natDegree ≤ d-4 := by
    by_cases z : q = 0
    · simp [z]
    rw [e,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C] at hp
    omega
  refine ⟨_,Deg.scale (roots G u)⁻¹ ⟨q,hq,show ∀ t, q.eval t = q.eval t from fun _ => rfl⟩,?_⟩
  intro x
  rw [← ep,e,eval_mul,eval_sub,eval_X,eval_C,CharTwo.sub_eq_add]
  have := roots_ne hu
  field_simp
  ring

lemma factor [Infinite K] (hd : 5 ≤ d)
    (left : ∀ x, Deg (d+3) (fun r => f r x)) (right : ∀ r, Deg (d-3) (f r))
    (hs : ∀ i x, f (G.s i) x = 0) (ht : ∀ i, f (G.t i) (G.t i) = 0) :
    ∃ E : K → K → K, (∀ x, Deg (d-5) (fun r => E r x)) ∧
      (∀ r, Deg (d-4) (E r)) ∧ ∀ r x, f r x = roots G r * (r+x) * E r x := by
  have diag (r : K) : f r r = 0 := by
    refine (Deg.diag (F:=f) left right).zero G.distinct (by simp; omega) ?_ r
    rintro (i|i)
    · exact hs i _
    · exact ht i
  obtain ⟨v,hv,avoid⟩ := samples (d-5) (Set.range G.s) (Set.finite_range _)
  choose B hb eq using fun i => quotient (avoid i) (right (v i)) (diag _)
  let l := Lagrange.basis univ v
  let E := fun r x => ∑ i, (l i).eval r * B i x
  have le (x) : Deg (d-5) (fun r => E r x) := by
    refine Deg.eq (Deg.sum (F:=fun i r => B i x * (l i).eval r)
      (fun i => Deg.scale _ ⟨l i,?_,fun _ => rfl⟩)) ?_
    · simp [l,Lagrange.natDegree_basis hv.injOn (mem_univ i)]
    · intro r; simp only [E,mul_comm]
  have ri (r) : Deg (d-4) (E r) := Deg.sum (F:=fun i x => (l i).eval r * B i x)
    (fun i => (hb i).scale _)
  have er (i x) : E (v i) x = B i x := by
    unfold E
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [show (l i).eval (v i) = 1 from Lagrange.eval_basis_self hv.injOn (mem_univ _),one_mul]
    · intro j _ ne
      rw [show (l j).eval (v i) = 0 from Lagrange.eval_basis_of_ne ne (mem_univ _),zero_mul]
  have dr : Deg 7 (roots G) := ⟨Lagrange.nodal univ G.s,by simp [Lagrange.natDegree_nodal],
    fun r => by simp [Lagrange.eval_nodal,roots,CharTwo.sub_eq_add]⟩
  have lin (x : K) : Deg 1 (fun r => r+x) := ⟨X+C x,by simp,by simp⟩
  let w := Sum.elim G.s v
  have hw : Function.Injective w := combined G.hs hv (fun i j e => avoid j ⟨i,e⟩)
  refine ⟨E,le,ri,?_⟩
  intro r x
  have dx : Deg (1+(d-4)) (fun y => roots G r * (r+y) * E r y) :=
    (((lin r).scale (roots G r)).mul (ri r)).eq (by intro y; rw [add_comm y r])
  refine (right r).extend dx (Set.range w) (Set.finite_range _) ?_ x
  intro y hy
  have hy' : Function.Injective (fun _ : Unit => y) := Function.injective_of_subsingleton _
  have dy : Deg (d+3) (fun t => roots G t * (t+y) * E t y) := by
    rw [show d+3 = 7+1+(d-5) by omega]
    exact (dr.mul (lin y)).mul (le y)
  apply sub_eq_zero.mp
  refine ((left y).sub dy).zero (combined hw hy' (fun i _ e => hy ⟨i,e⟩)) (by simp; omega) ?_ r
  rintro ((i|i)|_)
  · change f (G.s i) y - roots G (G.s i) * _ * _ = 0
    have z : roots G (G.s i) = 0 := prod_eq_zero (mem_univ i) (CharTwo.add_self_eq_zero _)
    rw [z,zero_mul,zero_mul,hs,sub_zero]
  · simp only [w,Sum.elim_inl,Sum.elim_inr,eq,er,sub_self]
  · simp only [Sum.elim_inr,diag,CharTwo.add_self_eq_zero,mul_zero,zero_mul,sub_zero]
open Highest Coupled Extract NoPole
variable {h : ℕ} {A : MatrixU K 3 d h}

omit [CharP K 2] in
lemma top_term (act : Active 2 A) {p q : Index 3 d h} (ne : A p q ≠ 0) (hp : p.k+2=h) :
    q.k=h+3 ∧ 3 ≤ q.j ∧ q.j ≤ d := by
  have := act p q ne
  have := q.hk
  omega

def raw (A : MatrixU K 3 d h) (r x : K) :=
  ∑ p, ∑ q, if p.k+2=h then A p q * r^p.j * x^(q.j-3) else 0

omit [CharP K 2] in
lemma form_raw (act : Active 2 A) (r x y : K) :
    form A 2 r x y = raw A r x := by
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : A p q = 0
  · simp [e]
  by_cases hp : p.k+2=h
  · obtain ⟨hk,_,hj⟩ := top_term act e hp
    simp [reduced,hp,hk,min_eq_left hj,Nat.sub_eq_zero_of_le hj]
  · simp [hp]

lemma sample_raw (act : Active 2 A) (ht : ∀ j, G.t j ≠ 0) (i : Fin 7) (j : Fin (2*d)) (r : K) :
    highest A 2 r (G.t j) (G.s i) = raw A r (G.t j) := by
  rw [← form_eq A (fun p q ne => (act p q ne).2.2) _ _ _ _ (ht j) (sum_ne (a:=3) G i j),
    form_raw act]

theorem incidence_raw (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0)
    (act : Active 2 A) (inc : Incidence G A 2) :
    (∀ x, Deg (d+3) (fun r => raw A r x)) ∧ (∀ r, Deg (d-3) (raw A r)) ∧
    (∀ i x, raw A (G.s i) x = 0) ∧ (∀ j, raw A (G.t j) (G.t j) = 0) := by
  have right (r) : Deg (d-3) (raw A r) := by
    rw [show d-3 = d-1-2 by omega]
    exact (degree_x A (fun p q ne => (act p q ne).2.2) 2 r 0).eq fun x => form_raw act _ _ _
  refine ⟨fun x => ?_,right,?_,?_⟩
  · rw [add_comm d]
    exact (degree_r A 2 x 0).eq fun r => form_raw act _ _ _
  · intro i x
    refine (right _).zero G.ht (by simp; omega) (fun j => ?_) x
    rw [← sample_raw act ht i]
    exact (inc i j).1
  · intro j
    rw [← sample_raw act ht 0]
    exact (inc 0 j).2

#print axioms factor
#print axioms incidence_raw
end
end Harborth.BasePaper.Spoke.Seven
