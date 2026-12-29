import Published567ArmsDefs
import Published567Spokes

/-! §2. Two straight radial arms at any interior point of a simple
polygonal arc, including corners. No transversality is required. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y c : Point} {S : Set Point} {r : ℝ}

theorem Polygon.arms (P : Polygon x y S) (hc : c ∈ S) (xc : x ≠ c) (cy : c ≠ y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → Nonempty (ArmsAt x y c S r) := by
  obtain ⟨A,B,left,right,rfl,only⟩ := P.split_at hc xc cy
  obtain ⟨α,pa,h⟩ := left.reverse.spoke
  obtain ⟨β,pb,k⟩ := right.spoke
  refine ⟨min α β,lt_min pa pb,?_⟩
  intro r pr hr
  obtain ⟨p,L,hp,pl,rfl,far⟩ := h r pr (lt_min_iff.mp hr).1
  obtain ⟨q,R,hq,qr,rfl,out⟩ := k r pr (lt_min_iff.mp hr).2
  have small : square c c < r^2 := by simpa [square] using pow_pos pr 2
  have off : c ∉ L := fun hit =>
    (far c hit (fun e => small.ne (e.symm ▸ hp))).not_ge small.le
  have apart : Disjoint L R := Set.disjoint_left.mpr fun z l v =>
    off ((only z (.inl l) (.inl v)) ▸ l)
  have ne : p ≠ q := fun e => Set.disjoint_left.mp apart pl.ends.1 (e.symm ▸ qr.ends.1)
  exact ⟨⟨p,q,L,R,ne,hp,hq,pl.reverse,qr,apart,far,out,rfl⟩⟩

lemma radial_le {p z : Point} (h : square c p = r^2) (hz : z ∈ segment ℝ c p) :
    square c z ≤ r^2 ∧ (square c z = r^2 → z = p) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [radial_sq,← h]
  rcases ht.2.eq_or_lt with e|e
  · simp [e]
  by_cases ne : p = c
  · simp [ne,square]
  have lt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ e ht.1 (by decide : 2 ≠ 0))
    (square_pos ne)
  rw [one_pow,one_mul] at lt
  exact ⟨lt.le,fun h => (lt.ne h).elim⟩

namespace ArmsAt
variable (A : ArmsAt x y c S r)

theorem closed :
    S ∩ {z | square c z ≤ r^2} = segment ℝ c A.p ∪ segment ℝ c A.q := by
  conv_lhs => rw [A.cover]
  ext z
  constructor
  · rintro ⟨(l|p)|(v|q),bound⟩
    · have eq : z = A.p := by_contra fun h => (A.before _ l h).not_ge bound
      exact .inl (eq.symm ▸ right_mem_segment ℝ _ _)
    · exact .inl p
    · have eq : z = A.q := by_contra fun h => (A.after _ v h).not_ge bound
      exact .inr (eq.symm ▸ right_mem_segment ℝ _ _)
    · exact .inr q
  · rintro (p|q)
    · exact ⟨.inl (.inr p),(radial_le A.first p).1⟩
    exact ⟨.inr (.inr q),(radial_le A.second q).1⟩

theorem ports : S ∩ {z | square c z = r^2} = {A.p,A.q} := by
  ext z
  constructor
  · rintro ⟨hz,eq⟩
    change square c z = r^2 at eq
    have hit : z ∈ S ∩ {u | square c u ≤ r^2} := ⟨hz,eq.le⟩
    rw [A.closed] at hit
    exact hit.imp (fun h => (radial_le A.first h).2 eq) (fun h => (radial_le A.second h).2 eq)
  · rintro (e|e)
    · subst z
      exact ⟨(Set.ext_iff.mp A.cover A.p).mpr (.inl (.inl A.left.ends.2)),A.first⟩
    · change z = A.q at e
      subst z
      exact ⟨(Set.ext_iff.mp A.cover A.q).mpr (.inr (.inl A.right.ends.1)),A.second⟩

#print axioms Polygon.arms
#print axioms closed
#print axioms ports
end ArmsAt
end
end Harborth.Arc.Disks
