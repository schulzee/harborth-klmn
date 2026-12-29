import ParallelSmallOddSpoke

/-! In the pole-free case the return tree can be based on any column.
The sum of two column stars is a cycle for every required power. -/
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Upper Harborth.BasePaper.Pencil Finset
noncomputable section
variable {K : Type} [Field K] {l m n b : ℕ} (s : Fin l → K) (P : TripArc.Stars l m n)

def col (n : ℕ) (k : Fin m) : Port K (Fin l) l m n :=
  ⟨fun i => .inl (i,k),fun i a => (den s i)⁻¹ * s i ^ a,fun i r => s i ^ r⟩

def column (s : Fin l → K) (k i : Fin m) (e : ℕ) : Edge l m n → K
  | .inl (u,j) => (if j = k then (den s u)⁻¹ * s u ^ e else 0) +
                   (if j = i then (den s u)⁻¹ * s u ^ e else 0)
  | .inr _ => 0

lemma column_sum (k i : Fin m) (e : ℕ) (f : Edge l m n → K) :
    ∑ z, column s k i e z * f z =
      (∑ u, (den s u)⁻¹ * s u ^ e * f (.inl (u,k))) +
       ∑ u, (den s u)⁻¹ * s u ^ e * f (.inl (u,i)) := by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,column,add_mul,sum_add_distrib,ite_mul]

variable [CharP K 2]
lemma column_cycle (hs : Function.Injective s) (k i : Fin m) (e : ℕ) (he : e + 1 < l) :
    Harborth.Ribbon.cycle Harborth.BasePaper.PL.first Harborth.BasePaper.PL.lastV
      (column (n:=n) s k i e) := by
  apply cycle_of_stars
  · intro v
    simp [Fintype.sum_sum_type,starA,column,sum_add_distrib,CharTwo.add_self_eq_zero]
  · intro j
    have z := Harborth.BasePaper.Pencil.moment _ hs e (by simp; omega)
    by_cases a : j = k <;> by_cases b : j = i <;>
      simp [Fintype.sum_sum_type,starB,column,a,b,sum_add_distrib,z]
  · intro v
    simp [Fintype.sum_sum_type,starC,column]

lemma order (i : Fin m) (size : l = 2*b+3) :
    ∃ o : Fin (2*b+3) ≃ Fin l, ∀ j k, j ≠ k →
      P.matrix K (.inl (o j,i)) (.inl (o k,i)) = if j < k then 1 else 0 := by
  let v : V l m n := .inr (.inl i)
  let edge : Fin l → Edge l m n := fun u => .inl (u,i)
  have inc (a : Fin l) : incident v (edge a) := by simp [incident,v,ends,edge]
  have inj : Function.Injective edge := by intro a b; simp [edge]
  let f (a : Fin l) := P.order v (other v (edge a))
  have hf : Function.Injective f := by
    intro a b e
    obtain ⟨p,hp⟩ := other_incident (inc a)
    obtain ⟨q,hq⟩ := other_incident (inc b)
    by_cases eq : other v (edge a) = other v (edge b)
    · rw [← eq] at q
      exact inj (unique_edge (inc a) (inc b) p q (fun z => hp (congrArg color z)))
    exact (P.distinct _ _ _ hp hq eq e).elim
  let u := Equiv.ofInjective f hf
  let o := Fintype.orderIsoFinOfCardEq (Set.range f) (k := 2*b+3)
    (by rw [← Fintype.card_congr u]; simpa using size)
  let a := o.toEquiv.trans u.symm
  refine ⟨a,fun j k h => ?_⟩
  change P.matrix K (edge (a j)) (edge (a k)) = _
  rw [star_order P (inc _) (inc _) (inj.ne (a.injective.ne h))]
  have e (r) : u (a r) = o r := by simp [a]
  have ord : f (a j) < f (a k) ↔ j < k := by
    change u (a j) < u (a k) ↔ _
    rw [e,e,o.lt_iff_lt]
  exact if_congr ord rfl rfl

end
end Harborth.BasePaper.Spoke.NoPole
