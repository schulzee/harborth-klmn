import NineLocalMinor
namespace Harborth.EvenStage.Nine.Limit.Pairs
open Harborth.Paper1 Finset
noncomputable section
variable {K ι : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] {q : ℕ}
    {u : Ix → K} {O : Finset Ix} {M : ι → Mask}
set_option maxHeartbeats 2000000

private lemma retained (ho : O.card ≤ 1) (a b : Ix) (ne : a ≠ b) :
    ∃ i : Target O, i.val = a ∨ i.val = b := by
  by_cases h : a ∈ O
  · have hb : b ∉ O := fun g => ne (card_le_one.mp ho a h b g)
    exact ⟨⟨b,hb⟩,.inr rfl⟩
  exact ⟨⟨a,h⟩,.inl rfl⟩

omit [Algebra (ZMod 2) K] in
private lemma bit_sum (p q : Bool) :
    ((p ^^ q).toNat : K) = p.toNat + (q.toNat : K) := by
  cases p <;> cases q <;> simp [CharTwo.add_self_eq_zero]

variable (P : Pairs q)
def coeff (u : Ix → K) (δ : ℕ) (Q : Fin q → K) (e : Fin q) :=
  cutWeight (P.endPt u) (P.L e) (P.R e) * u (P.L e) ^ δ * (∑ i, Q i * u (P.L e) ^ i.val)

omit [CharP K 2] in
lemma active (ind : AlgebraicIndependent (ZMod 2) u) (δ : ℕ) {Q : Fin q → K} (nq : Q ≠ 0) :
    P.coeff u δ Q ≠ 0 := by
  intro z
  apply nq
  funext i
  apply Harborth.ParallelSmallOdd.series_inj (ind.injective.comp P.hl) le_rfl (c:=Q) _ i
  intro e
  have nc : cutWeight (P.endPt u) (P.L e) (P.R e) ≠ 0 := by
    apply cut_ne
    intro k ka kb
    rw [((P.shape ind.injective).1 e _).mpr (.inl rfl),ne_comm]
    exact mt ((P.shape ind.injective).1 e k).mp (not_or.mpr ⟨ka,kb⟩)
  have ev := (mul_eq_zero.mp (show P.coeff u δ Q e = 0 from congrFun z e)).resolve_left
    (mul_ne_zero nc (pow_ne_zero δ (nz ind _)))
  simpa only [Function.comp_apply,Harborth.ParallelSmallOdd.series,smul_eq_mul,mul_comm] using ev

omit [Algebra (ZMod 2) K] in
lemma out_eq (u : Ix → K) (δ : ℕ) (Q : Fin q → K) (N : Mask) (r : Fin 2) (j : Ix) :
    out (P.endPt u) (P.weights u) N δ Q r j =
    ∑ e, P.coeff u δ Q e * u (P.L e)^r.val * (u (P.L e)+P.endPt u j) *
      (N (P.L e) j ^^ N (P.R e) j).toNat := by
  let W (i : Ix) := P.endPt u i ^ (δ+r.val) * (P.endPt u i+P.endPt u j) *
    (∑ k, Q k * P.endPt u i ^ k.val) * (N i j).toNat
  trans ∑ i, P.weights u i * W i
  · exact sum_congr rfl fun i _ => by unfold W; ring
  simp only [weights,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_subset (subset_univ ({P.L e,P.R e} : Finset Ix)) (by
    intro i _ h
    simp only [mem_insert,mem_singleton] at h
    rw [if_neg h,zero_mul])]
  rw [sum_insert (by simp [P.sep]),sum_singleton,if_pos (.inl rfl),if_pos (.inr rfl),bit_sum]
  simp only [W,endPt,P.left,P.right,coeff,pow_add]
  ring

theorem relation (ind : AlgebraicIndependent (ZMod 2) u) (ho : O.card ≤ 1)
    (δ : ℕ) (Q : Fin q → K) (ne : Q ≠ 0) (h : ∀ k, Kernel u (M k) O δ Q)
    (s t : Fin q) (st : s ≠ t) :
    ∃ c : Fin q → K, c ≠ 0 ∧ ∀ k (r : Fin 2), ∃ α β : K, ∀ j, j ∉ O →
      ∑ e, c e * P.endPt u (P.L e)^r.val * (P.endPt u (P.L e)+P.endPt u j) *
        (M k (P.L e) j ^^ M k (P.R e) j).toNat = α + P.endPt u j * β := by
  classical
  let N := fun i : Set.range M => i.val
  have e : ∀ k, Kernel u (N k) O δ Q := by
    rintro ⟨m,k,rfl⟩
    exact h k
  have g := collapse P s ind (kernel_dep u N δ Q ne e)
  obtain ⟨i,hi⟩ := retained ho _ _ (P.sep s s)
  obtain ⟨j,hj⟩ := retained ho _ _ (P.sep t t)
  have ij : P.endPt u i ≠ P.endPt u j := by
    rw [((P.shape ind.injective).1 s _).mpr hi,((P.shape ind.injective).1 t _).mpr hj]
    exact ind.injective.ne (P.hl.ne st)
  obtain ⟨V,nv,aff⟩ := dep_affine g i j ij
  refine ⟨P.coeff u δ V,P.active ind δ nv,fun k r => ?_⟩
  have a := aff ⟨M k,k,rfl⟩ r
  simpa only [P.out_eq,N,endPt,P.left] using a

#print axioms relation
end
end Harborth.EvenStage.Nine.Limit.Pairs
