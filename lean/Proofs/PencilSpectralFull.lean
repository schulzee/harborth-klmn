import PencilSpectralPartial
import PencilSpectral

/-! All-odd face argument for arbitrary regular polygonal walks.
Use independent *meetings* with at least one proper crossing, not just odd pairs.
This permits the vertical sweep to handle multiple intersections. No simple
connectivity or Jordan-curve hypothesis is needed. -/
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ} (D : Drawing a b c)

lemma charge_walk {v : Vertex a b c} {p : Ribbon.Point} {ss : List Segment}
    (hw : Walk (D.pos v) p ss) (f : E a b c → K) (hf : cycle PL.first PL.lastV f) :
    (∑ e, f e * interaction K (D.pathOf e) ss) =
    ((rays D K v).map f).sum + charge D p.1 p.2 f := by
  rw [rays_sum,charge]
  have ht := annihilate hf (fun v => potA K (D.pos v) ss)
  have eq (e) : interaction K (D.pathOf e) ss =
      (potA K (D.pos (PL.first e)) ss + potA K (D.pos (PL.lastV e)) ss) +
      (potB K (D.pos v) (D.pathOf e) + potB K p (D.pathOf e)) :=
    telescopeBoth K (D.path _ _ (edge_color e)) hw
  simp_rw [eq]
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add]
  conv => lhs; arg 2; ext e; rw [mul_add]
  rw [Finset.sum_add_distrib,ht,zero_add]

lemma membership (i : Piece D) : seg D i ∈ D.pathOf i.1 := List.get_mem _ _

theorem ties : Ties D := by
  intro i j p hi hj
  by_cases he : j.1 = i.1
  · exact .inl he
  by_cases hm : Meet D j.1 i.1
  · exact .inr hm
  exact (touches he hm (membership D j) (membership D i) hi hj).elim

theorem sweep : Sweep D K := by
  intro i x hg hl hr f hf
  let s := seg D i
  let p : Ribbon.Point := (x,s.y x)
  have hp : interior s p := ⟨hl,hr,rfl⟩
  obtain ⟨ss,tt,h⟩ := List.append_of_mem (membership D i)
  have walk : Walk (D.pos (ends i.1).1) (D.pos (ends i.1).2) (D.pathOf i.1) :=
    D.path _ _ (edge_color i.1)
  rw [h] at walk
  obtain ⟨u,w,hu,ha,hw⟩ := walk_split walk
  have hcut : Walk u p [lead s p hp u] := .cons (lead_end hp (side_left ha)) (.nil _)
  have hz := charge_walk D (walk_join hu hcut) f hf.cyc
  have hsum : (∑ e, f e * interaction K (D.pathOf e) (ss ++ [lead s p hp u])) =
      before D (ends i.1).1 i.1 f := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e = i.1
    · rw [he,hf.zero]; simp
    by_cases hm : Meet D e i.1
    · rw [hf.skip e hm]; simp
    rw [truncated K D h hp hg ha hu hw he hm]
    simp [mul_ite]
  rw [hsum] at hz
  unfold Integral
  rw [hz,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem faces_full [Infinite K] (L : Labels K a b c) : FacesFull L D a b c :=
  from_paths D L (paths_of_sweep D (sweep D) (ties D)).some

theorem spectral_full : SpectralFull := by
  intro a b c hc D
  let _ := charTwo (2*a+1) (2*b+1) (2*c+1)
  let _ := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*c+1) (by omega)
  exact faces_full D _

#print axioms sweep
#print axioms spectral_full
end
end Harborth.BasePaper.Pencil.Spectrum
