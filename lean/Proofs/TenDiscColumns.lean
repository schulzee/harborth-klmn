import TenDiscGauge
import TenWeightPoly

namespace Harborth.EvenStage.Ten.Discrepancy
open Harborth.Paper1 Harborth.EvenScalar Finset Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (D : Data K 9 10) (M : Terms K) (U : K → K → K → K)
    (P : Slice K)

def exceptional := univ.filter fun j => atCol P (D.u j) = 0

lemma exceptional_card (hp : P ≠ 0) : (exceptional D P).card ≤ 2 := by
  by_contra! big
  let f : Col → (Fin 2 → K) →ₗ[K] (Fin 2 → K) := fun _ => LinearMap.id
  have z := Eight.fixed_map D.u f P (fun _ => 0) (exceptional D P)
    (by
      intro j hj
      simpa [f,atCol] using (mem_filter.mp hj).2)
    LinearMap.id D.hu (by simp [f]; omega)
  exact hp (funext z)

def strip (b : ℕ) (s v y : K) := (s+y)*U s v y*y^b
def list (b : ℕ) (j : Col) := block D M j (strip U b)

lemma moments {r : Row} {t : Col} (sum : ∀ F, Box 7 8 7 F → HH D r t F = total D M F)
    (box : Box 3 3 1 U)
    (mom : ∀ i b : ℕ, i ≤ 5 → b ≤ 5 → HH D r t (fun s v y => (s+y)*U s v y*v^i*y^b) = 0)
    {b : ℕ} (hb : b ≤ 5) (i : ℕ) (hi : i ≤ 5) :
    ∑ j, list D M U b j * D.u j ^ i = 0 := by
  have h := mom i b hi hb
  have hf : Box 7 8 7 (fun s v y => (s+y)*U s v y*v^i*y^b) := by
    have e := (Box.w.mul box (g:=4) (h:=3) (i:=2) le_rfl le_rfl le_rfl).mul (Box.powers 0 i b)
      (g:=7) (h:=8) (i:=7) (by omega) (by omega) (by omega)
    simpa only [pow_zero,one_mul,mul_assoc] using e
  rw [sum _ hf] at h
  rw [← h]
  simp only [total,list,block,strip,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
private lemma sparse_columns {T : Finset Col} (u : Fin 10 → K) (hu : Function.Injective u) (thin : T.card ≤ 5)
    (v : Fin 10 → K) (supp : ∀ b ∉ T, v b = 0)
    (z : ∀ l ≤ 5, (∑ b, v b * u b ^ l) = 0) : v = 0 := by
  let e := (Fintype.equivFin T).symm
  let f : Fin (Fintype.card T) → Fin 10 := fun i => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have eq : v ∘ f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp inj)
    intro i
    rw [← z i.val (by have h := Fintype.card_coe T; omega)]
    apply Fintype.sum_of_injective f inj
    · intro b out
      have hb : b ∉ T := fun t => out ⟨e.symm ⟨b,t⟩,by simp [f]⟩
      rw [supp b hb,zero_mul]
    exact fun _ => rfl
  funext b
  by_cases t : b ∈ T
  · simpa [f] using congrFun eq (e.symm ⟨b,t⟩)
  exact supp b t

variable {D M U P}

lemma weighted {L : Col → K} (z : ∀ i ≤ 5, ∑ j, L j * D.u j^i = 0)
    (A : K[X]) (ha : A.natDegree ≤ 2) {g : ℕ} (hg : g ≤ 2) :
    ∑ j, L j * (A.eval (D.u j) * D.u j^g) = 0 := by
  simp only [eval_eq_sum_range' (show A.natDegree < 3 by omega),sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_zero (A.coeff i),← z (i+g) (by have := mem_range.mp hi; omega),mul_sum]
  exact sum_congr rfl fun _ _ => by rw [pow_add]; ring

variable [CharP K 2]

lemma column_zero
    (supp : ∀ p j q, p ≠ q → M p j q ≠ 0 → root (D.x p) (atCol P (D.u j)) = 0)
    (small : (occupied D.x D.u P).card ≤ 5) (b : ℕ)
    (z : ∀ i ≤ 5, ∑ j, list D M U b j * D.u j^i = 0) :
    list D M U b = 0 := by
  refine sparse_columns D.u D.hu small _ ?_ z
  intro j hj
  unfold list block
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases pq : p = q
  · subst q; simp [strip,CharTwo.add_self_eq_zero]
  have hz : M p j q = 0 := by
    by_contra nz
    exact hj (mem_filter.mpr ⟨mem_univ _,p,supp p j q pq nz⟩)
  simp [hz]

lemma scaled {A : K[X]} (g a b : ℕ) (j : Col)
    (supp : ∀ p j q, p ≠ q → M p j q ≠ 0 → root (D.x p) (atCol P (D.u j)) = 0)
    (off : ∀ i ∈ exceptional D P, A.eval (D.u i) = 0)
    (w : K) (hw : ∀ p, atCol P (D.u j) ≠ 0 → root (D.x p) (atCol P (D.u j)) = 0 → D.x p = w) :
    block D M j (fun s v y => A.eval v * U s v y * v^g * ((s+y)*s^a*y^b)) =
      w^a * (list D M U b j * (A.eval (D.u j) * D.u j^g)) := by
  unfold list block
  simp only [sum_mul,mul_sum,strip]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases pq : p = q
  · subst q; simp [CharTwo.add_self_eq_zero]
  by_cases nz : M p j q = 0
  · simp [nz]
  by_cases ex : atCol P (D.u j) = 0
  · simp [off j (mem_filter.mpr ⟨mem_univ _,ex⟩)]
  rw [← hw p ex (supp p j q pq nz)]
  ring

theorem all_scaled [Infinite K] (F : Subfield K) (xf : ∀ p, D.x p ∈ F)
    (hu : AlgebraicIndependent F D.u) (hp : P ≠ 0)
    (supp : ∀ p j q, p ≠ q → M p j q ≠ 0 → root (D.x p) (atCol P (D.u j)) = 0)
    (A : K[X]) (ha : A.natDegree ≤ 2) (off : ∀ i ∈ exceptional D P, A.eval (D.u i) = 0)
    (g a b : ℕ) (hg : g ≤ 2)
    (z : ∀ i ≤ 5, ∑ j, list D M U b j * D.u j^i = 0) :
    total D M (fun s v y => A.eval v * U s v y * v^g * ((s+y)*s^a*y^b)) = 0 := by
  have uniq (j : Col) (p : Row) (p0 : root (D.x p) (atCol P (D.u j)) = 0)
      (q : Row) (nz : atCol P (D.u j) ≠ 0) (q0 : root (D.x q) (atCol P (D.u j)) = 0) :
      D.x q = D.x p := by
    by_contra ne
    exact nz (two_roots ne q0 p0)
  by_cases large : 6 ≤ (occupied D.x D.u P).card
  · obtain ⟨p,hp'⟩ := fixed F D.x D.u D.hx xf hu P hp large
    unfold total
    rw [← mul_zero (D.x p ^ a),← weighted z A ha hg,mul_sum]
    exact sum_congr rfl fun j _ => scaled g a b j supp off _ (uniq j p (hp' _))
  have zero := column_zero supp (by omega) b z
  unfold total
  refine sum_eq_zero fun j _ => ?_
  obtain ⟨w,hw⟩ : ∃ w, ∀ p, atCol P (D.u j) ≠ 0 →
      root (D.x p) (atCol P (D.u j)) = 0 → D.x p = w := by
    by_cases ex : ∃ p, root (D.x p) (atCol P (D.u j)) = 0
    · obtain ⟨p,p0⟩ := ex
      exact ⟨_,uniq j p p0⟩
    exact ⟨0, fun p _ e => (ex ⟨p,e⟩).elim⟩
  rw [scaled g a b j supp off w hw,zero,Pi.zero_apply,zero_mul,mul_zero]

#print axioms all_scaled
end
end Harborth.EvenStage.Ten.Discrepancy
