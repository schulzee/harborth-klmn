import UpperReal

/-! General position relative to a fixed sweep direction. -/
namespace Harborth.Upper
open Harborth.MainConjecture Filter Topology
noncomputable section
variable {l m n : ℕ}

theorem distinct_abscissae (l m n : ℕ) :
    IsOpen {f : Place l m n | Function.Injective (fun i => (f i).1)} ∧
    Dense {f : Place l m n | Function.Injective (fun i => (f i).1)} := by
  let I := {p : V l m n × V l m n // p.1 ≠ p.2}
  let U (i : I) := {f : Place l m n | (f i.val.1).1 ≠ (f i.val.2).1}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_ne_fun (continuous_apply i.val.1).fst (continuous_apply i.val.2).fst
  have he : {f : Place l m n | Function.Injective (fun i => (f i).1)} = ⋂ i, U i := by
    ext f
    rw [Set.mem_iInter]
    constructor
    · intro h i
      exact Function.Injective.ne h i.property
    · intro h a b eq
      exact by_contra fun ne => h ⟨(a,b),ne⟩ eq
  rw [he]
  refine ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho ?_⟩
  intro i
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨x,hx⟩
  by_contra h
  have ha (v : V l m n) :
      AnalyticOnNhd ℝ (fun f : Place l m n => (f v).1) Set.univ := by
    intro z _
    have ev : AnalyticAt ℝ (fun f : Place l m n => f v) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Point) v).analyticAt z
    exact analyticAt_fst.comp ev
  have eq : (fun f : Place l m n => (f i.val.1).1) =ᶠ[𝓝 x]
      (fun f => (f i.val.2).1) := by
    filter_upwards [hw.mem_nhds hx] with y hy
    exact by_contra fun ne => h ⟨y,hy,ne⟩
  let witness : Place l m n := fun v => if v = i.val.1 then (1,0) else (0,0)
  have bad := congrFun ((ha _).eq_of_eventuallyEq (ha _) eq) witness
  simp [witness,i.property.symm] at bad

theorem perturbX {f : Place l m n} (hf : Valid f) :
    ∃ g : Place l m n, Valid g ∧ General g ∧
      Function.Injective (fun i => (g i).1) ∧ count g = count f := by
  obtain ⟨U,hs,hu,hx⟩ := mem_nhds_iff.mp (stable_near hf)
  obtain ⟨ho,hd⟩ := distinct_abscissae l m n
  obtain ⟨g,⟨hg,hi⟩,hgen⟩ := (dense_general l m n).inter_open_nonempty _ (hu.inter ho)
    (hd.inter_open_nonempty _ hu ⟨f,hx⟩)
  obtain ⟨inj,st⟩ := hs hg
  exact ⟨g,valid_of_stable inj st,hgen,hi,(count_eq st).symm⟩

theorem witnessX (l m n : ℕ) :
    ∃ g : Place l m n, Valid g ∧ General g ∧
      Function.Injective (fun i => (g i).1) ∧ crossings g = H l m n := by
  obtain ⟨g,v,j,i,k⟩ := perturbX (valid_place l m n)
  exact ⟨g,v,j,i,(crossings_eq v).trans (k.trans (count_place l m n))⟩

theorem perturbCrossings {f : Place l m n} (hf : Valid f) :
    ∃ g : Place l m n, Valid g ∧ General g ∧
      Function.Injective (fun i => (g i).1) ∧ crossings g = crossings f := by
  obtain ⟨g,v,j,i,k⟩ := perturbX hf
  exact ⟨g,v,j,i,(crossings_eq v).trans (k.trans (crossings_eq hf).symm)⟩

#print axioms witnessX
#print axioms perturbCrossings
end
end Harborth.Upper
