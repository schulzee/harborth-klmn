import Even47FanPrepare
namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Harborth.TripArc Filter Topology
open Harborth.TripArc.Ordinary Harborth.TripArc.Cut Harborth.Arc.Disks
noncomputable section
variable {l m n t : ℕ} {D : Drawing l m n} {L : Fin n → Layout l m}
  {U : D.asOrdinary.Sites} {M : D.asOrdinary.Windows U} {A : ∀ e, Lanes M e}


def foot (e : Edge l m n) (b : Bool) :=
  if b then (Upper.ends e).2 else (Upper.ends e).1

def anchor (M : D.asOrdinary.Windows U) (e : Edge l m n) (b : Bool) :=
  D.arc e (if b then stop M e else start M e)

def normal (A : ∀ e, Lanes M e) (e : Edge l m n) (b : Bool) :=
  if b then (A e).last else (A e).first

def window (M : D.asOrdinary.Windows U) (e : Edge l m n) (b : Bool) :=
  Seg (D.pos (foot e b)) (anchor M e b)

lemma transverse (A : ∀ e, Lanes M e) (e : Edge l m n) (b : Bool) :
    Band.side (D.pos (foot e b)) (normal A e b) (anchor M e b) ≠ 0 := by
  cases b
  · change Band.side (D.pos (Upper.ends e).1) (A e).first (D.arc e (start M e)) ≠ 0
    rw [← D.start]
    exact LT.lt.ne (A e).begin_left
  change Band.side (D.pos (Upper.ends e).2) (A e).last (D.arc e (stop M e)) ≠ 0
  rw [← D.finish]
  exact (left_finish (A e).end_left).ne'

lemma window_subset (ch : Chords M) (e : Edge l m n) (b : Bool) :
    window M e b ⊆ Set.range (D.arc e) := by
  cases b
  · change Seg (D.pos (Upper.ends e).1) (D.arc e (start M e)) ⊆ _
    rw [← D.start]
    exact (initial_segment ch e).subset.trans (Set.image_subset_range _ _)
  change Seg (D.pos (Upper.ends e).2) (D.arc e (stop M e)) ⊆ _
  rw [← D.finish,Seg,segment_symm]
  exact (final_segment ch e).subset.trans (Set.image_subset_range _ _)

def atC (p : Port l m) : Bool := p.elim (fun _ => false) (fun _ => true)
@[simp] lemma foot_old (p : Port l m) (v : Fin n) :
    foot (oldStar p v) (atC p) = cVertex v := by cases p <;> rfl

lemma whole_ray {c y d : Point} (ne : y ≠ c)
    (h : ∀ᶠ x in 𝓝 c, x ∈ Seg c y → On c d x) :
    ∃ r : ℝ, 0 < r ∧ y = c + r • d := by
  have tend : Tendsto (fun u : ℝ => c + u • (y-c)) (𝓝[>] 0) (𝓝 c) := by
    have k : Continuous (fun u : ℝ => c + u • (y-c)) := by fun_prop
    simpa using (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have ap : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,g,hu,ub⟩ := ((tend.eventually h).and (ap.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
  change 0 < u at hu
  obtain ⟨r,hr,e⟩ := g (by rw [Seg,segment_eq_image']; exact ⟨u,⟨hu.le,le_of_lt ub⟩,rfl⟩)
  have he : y = c + (r/u) • d := by
    rw [div_eq_inv_mul, mul_smul, ← add_left_cancel e,inv_smul_smul₀ hu.ne',add_sub_cancel]
  refine ⟨_,lt_of_le_of_ne (div_nonneg hr hu.le) ?_,he⟩
  intro z
  exact ne (by simpa [← z] using he)

lemma ray (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (v : Fin n) (p : Port l m) :
    ∃ r : ℝ, 0 < r ∧ anchor M (oldStar p v) (atC p) = center D v + r • dir (L v) p := by
  apply whole_ray
  · have k := transverse A (oldStar p v) (atC p)
    rw [foot_old] at k
    intro a
    simp [a,center,Band.side,det] at k
  filter_upwards [h v p] with x b hx
  exact b (window_subset ch _ (atC p) (by rw [window,foot_old]; exact hx))

#print axioms ray

def denom (L : Layout l m) (p : Port l m) (u : Point) :=
  u.1 - (dir L p).2 * (L.slot p:ℝ) * u.2

lemma denom_ne (ch : Chords M) (h : Guided D.asOrdinary L) (A : ∀ e, Lanes M e)
    (v : Fin n) (p : Port l m) :
    denom (L v) p (normal A (oldStar p v) (atC p)) ≠ 0 := by
  obtain ⟨r,_,he⟩ := ray ch h A v p
  have k := transverse A (oldStar p v) (atC p)
  rw [foot_old,he] at k
  generalize normal A (oldStar p v) (atC p) = u at *
  intro bad
  apply k
  rw [denom,sub_eq_zero] at bad
  by_cases a : (L v).top p <;> simp [dir,a,center,Band.side,det] at bad ⊢ <;>
    rw [bad] <;> ring

#print axioms denom_ne

