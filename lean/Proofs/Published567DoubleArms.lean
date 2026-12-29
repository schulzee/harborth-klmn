import Published567Between

/-! §2. Cut at two distinct interior points of a polygonal arc.
Each cut produces two ports on its own circle. The three retained
polygonal pieces miss both closed disks apart from those four ports. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section
variable {x y c d : Point} {S : Set Point}

private lemma far (P : Polygon x y S) (off : c ∉ S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → ∀ z ∈ S, r^2 < square c z := by
  have compact : IsCompact S := by
    obtain ⟨γ,_,rfl⟩ := P.path
    exact isCompact_range γ.continuous
  obtain ⟨w,hw,mn⟩ := compact.exists_isMinOn ⟨x,P.ends.1⟩
    (show Continuous (square c) by unfold square; fun_prop).continuousOn
  have ne : w ≠ c := fun e => off (e ▸ hw)
  exact ⟨Real.sqrt (square c w),Real.sqrt_pos.mpr (square_pos ne),
    fun r pr hr z hz => ((Real.lt_sqrt pr.le).mp hr).trans_le (mn hz)⟩

private lemma separated {r s : ℝ} (pr : 0 < r) (ps : 0 < s)
    (hr : r < Real.sqrt (square c d) / 2) (hs : s < Real.sqrt (square c d) / 2) :
    Disjoint {z | square c z ≤ r^2} {z | square d z ≤ s^2} := by
  have a := (Real.lt_sqrt (show 0 ≤ 2*r by positivity)).mp
    (show 2*r < Real.sqrt (square c d) by linarith)
  have b := (Real.lt_sqrt (show 0 ≤ 2*s by positivity)).mp
    (show 2*s < Real.sqrt (square c d) by linarith)
  apply Set.disjoint_left.mpr
  intro z (u : square c z ≤ r^2) (v : square d z ≤ s^2)
  have h : square c d + square (c+d) (2 • z) = 2 * (square c z + square d z) := by
    simp [square,two_smul]; ring
  have n : 0 ≤ square (c+d) (2 • z) := by unfold square; positivity
  linarith

theorem Between.arms (T : Between x y c d S) (xc : x ≠ c) (dy : d ≠ y) (cd : c ≠ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r s : ℝ, 0 < r → r < ρ → 0 < s → s < ρ →
      Nonempty (DoubleArms x y c d S r s) := by
  obtain ⟨α,pa,fa⟩ := T.left.arms T.first xc T.cm
  obtain ⟨β,pb,fb⟩ := T.right.arms T.last T.md dy
  obtain ⟨γ,pg,fg⟩ := far T.right (show c ∉ T.B from fun h => T.cm (T.only c T.first h))
  obtain ⟨δ,pd,fd⟩ := far T.left (show d ∉ T.A from fun h => T.md (T.only d h T.last).symm)
  refine ⟨min (min α γ) (min (min β δ) (Real.sqrt (square c d)/2)),
    lt_min (lt_min pa pg) (lt_min (lt_min pb pd) (half_pos (Real.sqrt_pos.mpr (square_pos cd.symm)))),?_⟩
  intro r s pr hr ps hs
  obtain ⟨ra,rg⟩ := lt_min_iff.mp (lt_min_iff.mp hr).1
  obtain ⟨sb,sd⟩ := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hs).2).1
  obtain ⟨a⟩ := fa r pr ra
  obtain ⟨b⟩ := fb s ps sb
  have al : a.L ⊆ T.A := fun _ h => (Set.ext_iff.mp a.cover _).mpr (.inl (.inl h))
  have ar : a.R ⊆ T.A := fun _ h => (Set.ext_iff.mp a.cover _).mpr (.inr (.inl h))
  have bl : b.L ⊆ T.B := fun _ h => (Set.ext_iff.mp b.cover _).mpr (.inl (.inl h))
  have br : b.R ⊆ T.B := fun _ h => (Set.ext_iff.mp b.cover _).mpr (.inr (.inl h))
  have leftOff : Disjoint a.L T.B := by
    apply Set.disjoint_left.mpr
    intro z hz h
    exact Set.disjoint_left.mp a.apart hz ((T.only z (al hz) h).symm ▸ a.right.ends.2)
  have rightOff : Disjoint T.A b.R := by
    apply Set.disjoint_left.mpr
    intro z h hz
    exact Set.disjoint_left.mp b.apart ((T.only z h (br hz)).symm ▸ b.left.ends.1) hz
  have middle := a.right.join b.left (fun z h k => T.only z (ar h) (bl k))
  refine ⟨⟨a.p,a.q,b.p,b.q,a.L,a.R ∪ b.L,b.R,a.distinct,b.distinct,a.first,a.second,
    b.first,b.second,a.left,middle,b.right,?_,?_,leftOff.mono_right br,a.before,?_,?_,b.after,
    fun z hz => fd s ps sd z (al hz),fun z hz => fg r pr rg z (br hz),
    separated pr ps (lt_min_iff.mp (lt_min_iff.mp hr).2).2
      (lt_min_iff.mp (lt_min_iff.mp hs).2).2,?_⟩⟩
  · exact Set.disjoint_union_right.mpr ⟨a.apart,leftOff.mono_right bl⟩
  · exact Set.disjoint_union_left.mpr ⟨rightOff.mono_left ar,b.apart⟩
  · rintro z (h|h) ne
    · exact a.after z h ne
    exact fg r pr rg z (bl h)
  · rintro z (h|h) ne
    · exact fd s ps sd z (ar h)
    exact b.before z h ne
  · refine T.cover.trans ((congrArg₂ (fun X Y : Set Point => X ∪ Y) a.cover b.cover).trans ?_)
    ext z
    simp only [Set.mem_union]
    apply Iff.of_eq
    ac_rfl

theorem Polygon.double_arms (P : Polygon x y S) (hc : c ∈ S) (hd : d ∈ S)
    (xc : x ≠ c) (cy : c ≠ y) (xd : x ≠ d) (dy : d ≠ y) (cd : c ≠ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r s : ℝ, 0 < r → r < ρ → 0 < s → s < ρ →
      Nonempty (DoubleArms x y c d S r s) ∨ Nonempty (DoubleArms y x c d S r s) := by
  rcases P.between hc hd xc cy xd dy cd with ht|ht
  · obtain ⟨T⟩ := ht
    obtain ⟨ρ,h,k⟩ := T.arms xc dy cd
    exact ⟨ρ,h,fun r s a b u v => .inl (k r s a b u v)⟩
  obtain ⟨T⟩ := ht
  obtain ⟨ρ,h,k⟩ := T.arms cy.symm xd.symm cd
  exact ⟨ρ,h,fun r s a b u v => .inr (k r s a b u v)⟩

#print axioms Between.arms
#print axioms Polygon.double_arms
end
end Harborth.Arc.Disks
