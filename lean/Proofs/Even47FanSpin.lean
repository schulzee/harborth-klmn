import Even47FanPolar

namespace Harborth.Even47.Fan
open Harborth.Upper Harborth.Even47.Copy Harborth.Even47.Band Real Filter Topology
noncomputable section

def On (c d x : Point) := ∃ t : ℝ, 0 ≤ t ∧ x = c + t • d

theorem on_of_seg {c y x : Point} (h : x ∈ Seg c y) : On c (y-c) x := by
  rw [Seg,segment_eq_image'] at h
  obtain ⟨t,m,rfl⟩ := h
  exact ⟨t,m.1,rfl⟩

lemma rad_scale (t : ℝ) (ht : 0 ≤ t) (x : Point) : rad (t • x) = t*rad x := by
  have e : cp (t • x) = t • cp x := by apply Complex.ext <;> simp [cp]
  simp [rad,e,abs_of_nonneg ht]

lemma radial {c d x : Point} (h : On c d x) :
    c + polar (rad (x-c)) (heading d) = x := by
  obtain ⟨t,m,rfl⟩ := h
  rw [add_sub_cancel_left,rad_scale _ m,polar_scale,polar_back]

lemma radius_near {c : Point} {S : Set Point} (h : S ∈ 𝓝 c) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Point, rad (x-c) ≤ R → x ∈ S := by
  obtain ⟨ε,p,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε/2,by positivity,fun x m => sub ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def]
  have a : |(x-c).1| ≤ rad (x-c) := Complex.abs_re_le_norm (cp (x-c))
  have b : |(x-c).2| ≤ rad (x-c) := Complex.abs_im_le_norm (cp (x-c))
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_lt (by linarith) (by linarith)

variable {l m : ℕ}

def blend (R s : ℝ) := max 0 (2*s/R-1)
def spin (L : Layout l m) (d : Port l m → Point) (p : Port l m)
    (c : Point) (R : ℝ) (x : Point) :=
  c + polar (rad (x-c)) (turn L d p (blend R (rad (x-c))))

lemma spin_cont (L : Layout l m) (d : Port l m → Point) (p : Port l m)
    (c : Point) (R : ℝ) : Continuous (spin L d p c R) := by
  unfold spin turn blend polar
  fun_prop (disch := positivity)

lemma spin_rad (L : Layout l m) (d : Port l m → Point) (p : Port l m)
    (c : Point) (R : ℝ) (x : Point) :
    rad (spin L d p c R x - c) = rad (x-c) := by
  rw [spin,add_sub_cancel_left,rad_polar (rad (x-c)) _ (norm_nonneg _)]

lemma spin_boundary (L : Layout l m) (d : Port l m → Point) (p : Port l m)
    {c x : Point} {R : ℝ} (h : On c (d p) x) (pos : 0 < R) (e : rad (x-c) = R) :
    spin L d p c R x = x := by
  have k : blend R (rad (x-c)) = 1 := by
    rw [e,blend,mul_div_cancel_right₀ _ pos.ne']
    norm_num
  unfold spin turn
  rw [k]
  simp only [sub_self,zero_mul,one_mul,zero_add]
  unfold unwrap
  split <;> simpa only [polar_wrap] using radial h

lemma spin_inner (L : Layout l m) (d : Port l m → Point) (p : Port l m)
    {c x : Point} {R : ℝ} (pos : 0 < R) (e : rad (x-c) ≤ R/2) :
    On c (dir L p) (spin L d p c R x) := by
  have k : blend R (rad (x-c)) = 0 := by
    rw [blend,max_eq_left]
    exact sub_nonpos.mpr ((div_le_one pos).mpr (by linarith))
  unfold spin turn
  rw [k]
  simp only [sub_zero,one_mul,zero_mul,add_zero,aim_formula]
  exact ⟨_,mul_nonneg (norm_nonneg _) (cos_arctan_pos _).le,rfl⟩

lemma spin_collision {L : Layout l m} {d : Port l m → Point} {p q : Port l m}
    {c x y : Point} {R : ℝ} (rank : Ranked d L.o) (pos : 0 < R)
    (a : On c (d p) x) (b : On c (d q) y) (h : rad (x-c) ≤ R)
    (eq : spin L d p c R x = spin L d q c R y) : x = y ∧ (p = q ∨ x = c) := by
  have e : rad (x-c) = rad (y-c) := by
    rw [← spin_rad L d p c R x,eq,spin_rad]
  by_cases z : x = c
  · subst x
    have ey : y = c := sub_eq_zero.mp ((rad_zero _).mp (by rw [← e]; simp [rad_zero]))
    exact ⟨ey.symm,.inr rfl⟩
  have ht : blend R (rad (x-c)) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨le_max_left ..,max_le zero_le_one ?_⟩
    rw [sub_le_iff_le_add,div_le_iff₀ pos]
    linarith
  unfold spin at eq
  rw [← e] at eq
  have pq : p = q := turn_injective rank ht (rad_pos (sub_ne_zero.mpr z)) (add_left_cancel eq)
  subst q
  exact ⟨(radial a).symm.trans (by rw [e]; exact radial b),.inl rfl⟩

#print axioms spin_collision
end
end Harborth.Even47.Fan
