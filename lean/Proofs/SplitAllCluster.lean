import EvenTranslateRank
import EvenFieldShift

/-! Card 129 §3.2. Add two disjoint cluster multiplicities. Contract one
cluster toward zero while keeping all other labels fixed. Coefficient
induction replaces simultaneous specialization at independent centers. -/
namespace Harborth.EvenStage.Cluster
open OrderOne.Shift Finset Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K U V : Type} [Field K] [Fintype U] {N b q : ℕ}
    {x : Fin N → K} {A : Fin N → V → U → K} {S T : Finset (Fin N)}

/-- Full column rank of the polynomial evaluation matrix (7). -/
def Rate (x : Fin N → K) (A : Fin N → V → U → K) (S : Finset (Fin N)) (b : ℕ) :=
  ∀ z : ℕ → U → K,
    (∀ i ∈ S, ∀ v, ∑ j ∈ range b, ∑ u, A i v u * z j u * x i^j = 0) →
    ∀ j < b, ∀ u, z j u = 0

def Scale (x : Fin N → K) (A : Fin N → V → U → K) (S : Finset (Fin N)) :=
  ∃ φ : K →+* Fr K, (∀ i v u, φ (A i v u) = base (A i v u)) ∧
    (∀ i, φ (x i) = if i ∈ S then base (x i) * inc X else base (x i))

lemma Rate.mono (h : Rate x A S b) (sub : S ⊆ T) (le : q ≤ b) : Rate x A T q := by
  intro z hz j hj u
  let w := fun k v => if k < q then z k v else 0
  have e : ∀ i ∈ S, ∀ v, ∑ k ∈ range b, ∑ u, A i v u * w k u * x i^k = 0 := by
    intro i hi v
    rw [← sum_subset (range_mono le) (by
      intro k _ hk; simp [w,show ¬k<q from mt mem_range.mpr hk]),← hz i (sub hi) v]
    exact sum_congr rfl fun k hk => by simp [w,mem_range.mp hk]
  simpa only [w,if_pos hj] using h w e j (by omega) u

private lemma cleared (φ : K →+* Fr K) (z : ℕ → U → K) (b : ℕ) :
    ∃ (P : ℕ → U → K[X]) (r : Fr K), r ≠ 0 ∧
      ∀ j < b, ∀ u, inc (P j u) = r * φ (z j u) := by
  let f : Fin b × U → Fr K := fun a => φ (z a.1.val a.2)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰ f
  have nd : inc (d : K[X]) ≠ 0 :=
    (map_ne_zero_iff _ inc_inj).mpr (nonZeroDivisors.ne_zero d.property)
  have e (x) : ∃ p : K[X], inc p = inc (d : K[X]) * f x := by
    obtain ⟨p,hp⟩ := hd x
    rw [Algebra.smul_def] at hp
    exact ⟨p,hp⟩
  choose g hg using e
  refine ⟨fun j u => if h : j < b then g (⟨j,h⟩,u) else 0,_,nd,?_⟩
  intro j hj u
  simp only [dif_pos hj,hg,f]

private theorem coefficients (hs : Rate x A S b) (ht : Rate x A T q) (nz : ∀ i ∈ T, x i ≠ 0)
    (P : ℕ → U → K[X])
    (first : ∀ i ∈ S, ∀ v, ∑ j ∈ range (b+q), ∑ u,
      C (A i v u * x i ^ j) * P j u * X^j = 0)
    (second : ∀ i ∈ T, ∀ v, ∑ j ∈ range (b+q), ∑ u,
      C (A i v u * x i ^ j) * P j u = 0) :
    ∀ n j, j < b+q → ∀ u, (P j u).coeff n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have low (j : ℕ) (hj : j < b) (u : U) : (P j u).coeff n = 0 := by
      let z := fun k v => if k ≤ n+j then (P k v).coeff (n+j-k) else 0
      have e : ∀ i ∈ S, ∀ v, ∑ k ∈ range b, ∑ u, A i v u * z k u * x i^k = 0 := by
        intro i hi v
        have eq := congrArg (fun f : K[X] => f.coeff (n+j)) (first i hi v)
        simp only [finsetSum_coeff,coeff_mul_X_pow',coeff_C_mul,coeff_zero] at eq
        rw [← eq]
        have extra (k : ℕ) (hk : k ∈ range (b+q)) (out : k ∉ range b) :
            (∑ u, if k ≤ n+j then A i v u * x i ^ k * (P k u).coeff (n+j-k) else 0) = 0 := by
          simp only [mem_range] at hk out
          refine sum_eq_zero fun v _ => ?_
          split
          · rw [ih _ (by omega) k hk v,mul_zero]
          rfl
        rw [← sum_subset (range_mono (by omega : b ≤ b+q)) extra]
        refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
        unfold z; split <;> ring
      simpa [z] using hs z e j hj u
    have high (k : ℕ) (hk : k < q) (u : U) : (P (b+k) u).coeff n = 0 := by
      apply ht (fun j u => (P (b+j) u).coeff n) _ k hk u
      intro i hi v
      have eq := congrArg (fun f : K[X] => f.coeff n) (second i hi v)
      simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at eq
      rw [sum_range_add,sum_eq_zero (fun j hj => sum_eq_zero fun v _ => by
        rw [low j (mem_range.mp hj) v,mul_zero]),zero_add] at eq
      apply mul_left_cancel₀ (pow_ne_zero b (nz i hi))
      rw [mul_zero,← eq,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by rw [pow_add]; ring
    intro j hj u
    by_cases e : j < b
    · exact low j e u
    simpa [Nat.add_sub_of_le (le_of_not_gt e)] using high (j-b) (by omega) u

theorem Rate.add (hs : Rate x A S b) (ht : Rate x A T q) (dis : Disjoint S T)
    (nz : ∀ i ∈ T, x i ≠ 0) (sc : Scale x A S) : Rate x A (S ∪ T) (b+q) := by
  obtain ⟨φ,mat,node⟩ := sc
  intro z hz j hj u
  obtain ⟨P,r,nr,hp⟩ := cleared φ z (b+q)
  have all (i) (hi : i ∈ S ∪ T) (v) :
      ∑ k ∈ range (b+q), ∑ w, base (A i v w) * inc (P k w) * φ (x i)^k = 0 := by
    have e : r * φ (∑ k ∈ range (b+q), ∑ w, A i v w * z k w * x i^k) = 0 := by
      rw [hz i hi v,map_zero,mul_zero]
    rw [← e]
    simp only [map_sum,map_mul,map_pow,mul_sum,mat]
    exact sum_congr rfl fun k hk => sum_congr rfl fun w _ => by rw [hp _ (mem_range.mp hk)];ring
  have zero : P j u = 0 := by
    ext n
    rw [coeff_zero]
    refine coefficients hs ht nz P ?_ ?_ n j hj u
    · intro i hi v
      apply inc_inj
      rw [map_zero,← all i (mem_union_left _ hi) v,node,if_pos hi]
      simp only [map_sum,map_mul,map_pow,base,RingHom.comp_apply,mul_pow]
      exact sum_congr rfl fun k _ => sum_congr rfl fun w _ => by ring
    intro i hi v
    apply inc_inj
    rw [map_zero,← all i (mem_union_right _ hi) v,node,if_neg (disjoint_left.mp dis.symm hi)]
    simp only [map_sum,map_mul,map_pow,base,RingHom.comp_apply]
    exact sum_congr rfl fun k _ => sum_congr rfl fun w _ => by ring
  have e := hp j hj u
  rw [zero,map_zero] at e
  exact (map_eq_zero_iff φ φ.injective).mp ((mul_eq_zero.mp e.symm).resolve_left nr)

theorem disjoint_rates {ι : Type} (I : Finset ι) (S : ι → Finset (Fin N)) (r : ι → ℕ)
    (nz : ∀ i, x i ≠ 0) (sc : ∀ i ∈ I, Scale x A (S i))
    (dis : Set.PairwiseDisjoint ↑I S) (rate : ∀ i ∈ I, Rate x A (S i) (r i)) :
    Rate x A (I.biUnion S) (∑ i ∈ I, r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Rate]
  | @insert i I hi ih =>
    rw [sum_insert hi,biUnion_insert]
    apply (rate i (mem_insert_self _ _)).add
    · apply ih
      · exact fun j hj => sc j (mem_insert_of_mem hj)
      · intro j hj k hk ne
        exact dis (show j ∈ insert i I from mem_insert_of_mem hj) (show k ∈ insert i I from mem_insert_of_mem hk) ne
      exact fun j hj => rate j (mem_insert_of_mem hj)
    · apply disjoint_left.mpr
      intro u hu hv
      obtain ⟨j,hj,m⟩ := mem_biUnion.mp hv
      exact disjoint_left.mp (dis (show i ∈ insert i I from mem_insert_self _ _)
        (show j ∈ insert i I from mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) hu m
    · exact fun j _ => nz j
    exact sc _ (mem_insert_self _ _)

#print axioms Rate.add
#print axioms disjoint_rates
end
end Harborth.EvenStage.Cluster
