import Published567Ordinary

/-! §2. Count nonvertex meeting points without their edge labels.
Exchanging portions of edges can change the labels at other crossings.
Deleting a point without adding others still strictly decreases cost. -/
namespace Harborth.TripArc.Ordinary
open Harborth.Upper Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ} (D : Ordinary l m n)

def points : Set Point := {z | ∃ e d, e ≠ d ∧ z ∈ D.meetings e d}

theorem finite_points : D.points.Finite := by
  have h := Set.finite_iUnion (fun i => Set.finite_iUnion (fun j =>
    Set.finite_iUnion (fun ne : i ≠ j =>
      (show (D.meetings i j).Finite from (D.finite i j ne).sdiff))))
  apply h.subset
  rintro z ⟨i,j,ne,hit⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ne,hit⟩⟩⟩

lemma labels {z : Point} {a b : Edge l m n} (ab : a ≠ b) (hit : z ∈ D.meetings a b)
    (i j : Edge l m n) :
    (i ≠ j ∧ z ∈ D.meetings i j) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have which (k) (hk : z ∈ Set.range (D.arc k)) : k = a ∨ k = b := by
    by_contra! off
    exact D.noTriple a b k ab off.2.symm off.1.symm z hit.2 hit.1.1 hit.1.2 hk
  constructor
  · rintro ⟨ne,mem⟩
    rcases which i mem.1.1 with rfl|rfl <;> rcases which j mem.1.2 with rfl|rfl
    · exact (ne rfl).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    · exact (ne rfl).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨ab,hit⟩
    exact ⟨ab.symm,hit.1.symm,hit.2⟩

private def charge (z : Point) (i j : Edge l m n) : ℕ :=
  if i ≠ j ∧ z ∈ D.meetings i j then 1 else 0

private lemma twice {z : Point} (hz : z ∈ D.points) :
    ∑ i, ∑ j, D.charge z i j = 2 := by
  obtain ⟨a,b,ab,hit⟩ := hz
  have term (i j) : D.charge z i j =
      (if i = a then if j = b then 1 else 0 else 0) +
      (if i = b then if j = a then 1 else 0 else 0) := by
    unfold charge
    simp only [D.labels ab hit]
    split_ifs <;> simp_all
  simp only [term,sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ,if_true]

theorem cost_points : D.cost = D.points.ncard := by
  let P := D.finite_points.toFinset
  have pair (i j) : (if i = j then 0 else (D.meetings i j).ncard) =
      ∑ z ∈ P, D.charge z i j := by
    by_cases e : i = j
    · simp [e,charge]
    have eq : (↑(P.filter (fun z => i ≠ j ∧ z ∈ D.meetings i j)) : Set Point) = D.meetings i j := by
      ext z
      simp only [P,mem_coe,mem_filter,Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2.2,fun h => ⟨⟨i,j,e,h⟩,e,h⟩⟩
    simp only [if_neg e,charge,sum_boole,Nat.cast_id]
    exact (congrArg Set.ncard eq).symm.trans (Set.ncard_coe_finset _)
  unfold cost
  simp_rw [pair]
  have flip (i) : ∑ j, ∑ z ∈ P, D.charge z i j = ∑ z ∈ P, ∑ j, D.charge z i j := sum_comm
  simp_rw [flip]
  rw [sum_comm]
  have eq : ∑ z ∈ P, ∑ i, ∑ j, D.charge z i j = ∑ _z ∈ P, 2 :=
    sum_congr rfl fun _ h => D.twice (by simpa only [P,Set.Finite.mem_toFinset] using h)
  rw [eq,sum_const,smul_eq_mul,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact (Set.ncard_eq_toFinset_card _ D.finite_points).symm

theorem cost_lt_of_removed {E : Ordinary l m n} {z : Point} (hz : z ∈ D.points)
    (gone : z ∉ E.points) (old : E.points ⊆ D.points) : E.cost < D.cost := by
  rw [cost_points,cost_points]
  exact Set.ncard_lt_ncard ⟨old,fun h => gone (h hz)⟩ D.finite_points

#print axioms cost_points
#print axioms cost_lt_of_removed
end
end Harborth.TripArc.Ordinary
