import NineTargetRank
import NineLocal
import TenDiscRank

namespace Harborth.EvenStage.Nine.Affine
open Finset Harborth.EvenStage.Ten.Discrepancy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  {u : Ix → K} {δ : ℕ} {M N : Mask} {i k : Ix}
set_option maxHeartbeats 1400000

def rowDiff (A B : Mask) : Mask := fun i j => A i j ^^ B i j

omit [CharP K 2] [Algebra (ZMod 2) K] in
lemma eval_eq (Q : Fin 2 → K) (x : K) :
    (∑ e, Q e * x ^ e.val) = Ten.Discrepancy.root x Q := by
  simp [Ten.Discrepancy.root,Fin.sum_univ_two,mul_comm]

lemma xor_bits (a b c d e f : Bool) :
    ((a ^^ b) ^^ ((c ^^ d) ^^ (e ^^ f))) = ((a ^^ (c ^^ e)) ^^ (b ^^ (d ^^ f))) := by
  decide +revert

lemma active_root (ind : AlgebraicIndependent (ZMod 2) u) (cap : δ ≤ 2)
    (Q : Fin 2 → K) (h : Kernel u (rowDiff M N) ∅ δ Q)
    (ik : i ≠ k) (m : Gauge M {i} ∅) (n : Gauge N {k} ∅) (nm : ¬ Gauge M ∅ ∅) :
    Ten.Discrepancy.root (u i) Q = 0 := by
  obtain ⟨a,b,p⟩ := m
  obtain ⟨c,d,t⟩ := n
  let A := fun l => a l ^^ c l
  let B := fun l => b l ^^ d l
  let R := residual (rowDiff M N) A B
  have rr (l j : Ix) : R l j = (residual M a b l j ^^ residual N c d l j) :=
    xor_bits .. 
  have off (l j) (lj : l ≠ j) (hl : l ∉ ({i,k} : Finset Ix)) (hj : j ∉ (∅ : Finset Ix)) :
      R l j = false := by
    simp only [mem_insert,mem_singleton,not_or] at hl
    rw [rr]
    simp [residual,p l j lj (by simpa using hl.1) hj,t l j lj (by simpa using hl.2) hj]
  by_contra ne
  obtain ⟨z,hz⟩ := constant_row ind (by simp)
    (kernel_residual ind.injective _ A B h (by omega)) (S:={i,k})
    (by simp [ik]) off i (by simp) (by rw [eval_eq]; exact ne)
  apply nm
  refine ⟨fun l => if l = i then a i ^^ z else a l,b,?_⟩
  intro l j lj _ hj
  dsimp only
  by_cases li : l = i
  · subst l
    have eq := hz j lj hj
    change R i j = z at eq
    rw [rr] at eq
    simp only [residual,t i j lj (by simpa using ik) hj,Bool.xor_self,Bool.xor_false] at eq
    rw [if_pos rfl,← eq]
    generalize M i j = m'
    cases m' <;> cases a i <;> cases b j <;> rfl
  rw [if_neg li]
  exact p l j lj (by simpa using li) hj

lemma agree_source (ind : AlgebraicIndependent (ZMod 2) u) (cap : δ ≤ 2)
    (Q : Fin 2 → K) (nz : Q ≠ 0) (h : Kernel u (rowDiff M N) ∅ δ Q)
    (m : Gauge M {i} ∅) (n : Gauge N {k} ∅) (nm : ¬ Gauge M ∅ ∅) (nn : ¬ Gauge N ∅ ∅) :
    i = k := by
  by_contra ik
  have sw : rowDiff N M = rowDiff M N := by funext x y; exact Bool.xor_comm _ _
  exact nz (two_roots (ind.injective.ne ik)
    (active_root ind cap Q h ik m n nm)
    (active_root ind cap Q (by rw [sw]; exact h) (Ne.symm ik) n m nn))

lemma row_gauge (ind : AlgebraicIndependent (ZMod 2) u)
    (Q : Fin 2 → K) (nz : Q ≠ 0) (h : Kernel u M ∅ δ Q) :
    ∃ i, Gauge M {i} ∅ := by
  obtain ⟨i,g⟩ := local_affine u ind (fun _ : Unit => M) ∅ (by simp) δ Q nz (fun _ => h)
  exact ⟨i,g ()⟩

lemma common_source {I : Type} (ind : AlgebraicIndependent (ZMod 2) u) (cap : δ ≤ 2)
    (B : I → Mask) (S : Finset I)
    (sing : ∀ a ∈ S, ∃ v ≠ 0, Kernel u (B a) ∅ δ (v : Fin 2 → K))
    (pairs : ∀ a ∈ S, ∀ b ∈ S, ∃ v ≠ 0, Kernel u (rowDiff (B a) (B b)) ∅ δ (v : Fin 2 → K)) :
    ∃ i, ∀ a ∈ S, Gauge (B a) {i} ∅ := by
  have weak (i : Ix) (a : I) (g : Gauge (B a) ∅ ∅) : Gauge (B a) {i} ∅ := by
    obtain ⟨x,y,e⟩ := g
    exact ⟨x,y,fun l j lj _ hj => e l j lj (notMem_empty _) hj⟩
  by_cases h : ∃ a ∈ S, ¬ Gauge (B a) ∅ ∅
  · obtain ⟨a,ha,na⟩ := h
    obtain ⟨Q,nq,eq⟩ := sing a ha
    obtain ⟨i,g⟩ := row_gauge ind Q nq eq
    refine ⟨i,fun b hb => ?_⟩
    by_cases nb : Gauge (B b) ∅ ∅
    · exact weak _ _ nb
    obtain ⟨R,nr,er⟩ := sing b hb
    obtain ⟨k,f⟩ := row_gauge ind R nr er
    obtain ⟨P,np,ep⟩ := pairs a ha b hb
    rw [agree_source ind cap P np ep g f na nb]
    exact f
  push Not at h
  exact ⟨0,fun a ha => weak _ _ (h a ha)⟩

#print axioms common_source
end
end Harborth.EvenStage.Nine.Affine
