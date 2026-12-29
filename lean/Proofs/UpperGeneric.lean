import Upper
import Mathlib

open Filter Topology
namespace Harborth.Upper
noncomputable section
variable {l m n : ℕ}

private theorem dense_ne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E → ℝ)
    (ha : AnalyticOnNhd ℝ p Set.univ) (h : ∃ x, p x ≠ 0) : Dense {x | p x ≠ 0} := by
  obtain ⟨z,hz⟩ := h
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_contra h
  have eq : p =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact by_contra fun he => h ⟨y,hy,he⟩
  exact hz (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const eq) z)

private theorem dense_test {k : ℕ} [NeZero k] (p : (Fin k → Point) → ℝ)
    (ha : ∀ i : Fin k ↪ V l m n,
      AnalyticOnNhd ℝ (fun f : Place l m n => p (f ∘ i)) Set.univ)
    (z : Fin k → Point) (hz : p z ≠ 0) :
    IsOpen {f : Place l m n | ∀ i : Fin k ↪ V l m n, p (f ∘ i) ≠ 0} ∧
    Dense {f : Place l m n | ∀ i : Fin k ↪ V l m n, p (f ∘ i) ≠ 0} := by
  let U := fun i : Fin k ↪ V l m n => {f : Place l m n | p (f ∘ i) ≠ 0}
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_ne_fun (continuousOn_univ.mp (ha i).continuousOn) continuous_const
  have eq : {f : Place l m n | ∀ i : Fin k ↪ V l m n, p (f ∘ i) ≠ 0} = ⋂ i, U i := by
    ext x
    simp [U]
  rw [eq]
  refine ⟨isOpen_iInter_of_finite hU, dense_iInter_of_isOpen hU ?_⟩
  intro i
  apply dense_ne _ (ha i)
  refine ⟨z ∘ Function.invFun i, ?_⟩
  have eq' : z ∘ Function.invFun i ∘ i = z := funext fun a =>
    congrArg z (Function.leftInverse_invFun i.injective a)
  change p (z ∘ Function.invFun i ∘ i) ≠ 0
  rwa [eq']

private lemma analytic_det (a b c : V l m n) (x : Place l m n) :
    AnalyticAt ℝ (fun f => det (f a) (f b) (f c)) x := by
  have val (v : V l m n) : AnalyticAt ℝ (fun f : Place l m n => f v) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Point) v).analyticAt x
  have left (v) := analyticAt_fst.comp (val v)
  have right (v) := analyticAt_snd.comp (val v)
  exact (((left b).sub (left a)).mul ((right c).sub (right a))).sub
    (((right b).sub (right a)).mul ((left c).sub (left a)))

/-- Three disjoint lines through the respective endpoint pairs are not concurrent
if the last line's two intersections with the first two have distinct parameters. -/
def bracket (p : Fin 6 → Point) : ℝ :=
  det (p 0) (p 1) (p 4) * det (p 2) (p 3) (p 5) -
  det (p 0) (p 1) (p 5) * det (p 2) (p 3) (p 4)

def General (f : Place l m n) : Prop :=
  (∀ i : Fin 3 ↪ V l m n, det (f (i 0)) (f (i 1)) (f (i 2)) ≠ 0) ∧
  (∀ i : Fin 6 ↪ V l m n, bracket (f ∘ i) ≠ 0)

theorem dense_general (l m n : ℕ) : Dense {f : Place l m n | General f} := by
  have a := dense_test (l:=l) (m:=m) (n:=n) (fun p : Fin 3 → Point => det (p 0) (p 1) (p 2))
    (fun i x _ => analytic_det (i 0) (i 1) (i 2) x)
    ![(0,0),(1,0),(0,1)] (by change det (0,0) (1,0) (0,1) ≠ 0; norm_num [det])
  have b := dense_test (l:=l) (m:=m) (n:=n) bracket
    (fun i x _ =>
      ((analytic_det (i 0) (i 1) (i 4) x).mul (analytic_det (i 2) (i 3) (i 5) x)).sub
      ((analytic_det (i 0) (i 1) (i 5) x).mul (analytic_det (i 2) (i 3) (i 4) x)))
    ![(0,0),(1,0),(0,0),(0,1),(1,0),(0,1)] (by
      change det (0,0) (1,0) (1,0) * det (0,0) (0,1) (0,1) -
        det (0,0) (1,0) (0,1) * det (0,0) (0,1) (1,0) ≠ 0
      norm_num [det])
  apply dense_iff_inter_open.mpr
  intro U hu h
  obtain ⟨x,⟨hx,ha⟩,hb⟩ := b.2.inter_open_nonempty _ (hu.inter a.1)
    (a.2.inter_open_nonempty _ hu h)
  exact ⟨x,hx,ha,hb⟩

/-- Simultaneous stability of the signs tested at each edge. -/
def Stable (f g : Place l m n) : Prop :=
  ∀ a b c, color a ≠ color b → c ≠ a → c ≠ b →
    0 < det (f a) (f b) (f c) * det (g a) (g b) (g c)

theorem stable_near {f : Place l m n} (h : Valid f) :
    ∀ᶠ g in 𝓝 f, Function.Injective g ∧ Stable f g := by
  apply Filter.Eventually.and
  · have h' : ∀ᶠ g in 𝓝 f, ∀ a b, a ≠ b → g a ≠ g b := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ he => (he hab).elim
      have ev := (isOpen_ne_fun (continuous_apply a : Continuous fun g : Place l m n => g a)
        (continuous_apply b)).mem_nhds (h.1.ne hab)
      filter_upwards [ev] with g hg _
      exact hg
    filter_upwards [h'] with g hg a b he
    exact by_contra fun hne => hg a b hne he
  · unfold Stable
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases hc : color a ≠ color b ∧ c ≠ a ∧ c ≠ b
    · have ne := h.2 a b c hc.1 hc.2.1 hc.2.2
      have cont := continuousAt_const (y := det (f a) (f b) (f c)) |>.mul
        (analytic_det a b c f).continuousAt
      have ev := cont.eventually (eventually_gt_nhds (mul_self_pos.mpr ne))
      filter_upwards [ev] with g hg _ _ _
      exact hg
    · exact Eventually.of_forall fun _ i j k => (hc ⟨i,j,k⟩).elim

lemma valid_of_stable {f g : Place l m n} (hi : Function.Injective g) (h : Stable f g) :
    Valid g := by
  refine ⟨hi,fun a b c ab ca cb => ?_⟩
  exact right_ne_zero_of_mul (h a b c ab ca cb).ne'

private lemma same_test {a b c d : ℝ} (h : 0 < a*c) (k : 0 < b*d) :
    a*b < 0 ↔ c*d < 0 := by
  have p : 0 < a*b*(c*d) := by rw [mul_mul_mul_comm]; exact mul_pos h k
  rcases mul_pos_iff.mp p with ⟨x,y⟩ | ⟨x,y⟩
  · simp [not_lt_of_ge x.le, not_lt_of_ge y.le]
  · simp [x,y]

lemma bit_eq {f g : Place l m n} (h : Stable f g)
    (a b c d : V l m n) (ab : color a ≠ color b) (cd : color c ≠ color d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    bit (f a) (f b) (f c) (f d) = bit (g a) (g b) (g c) (g d) := by
  have left := same_test (h c d a cd ac ad) (h c d b cd bc bd)
  have right := same_test (h a b c ab ac.symm bc.symm) (h a b d ab ad.symm bd.symm)
  have eq : Cross (f a) (f b) (f c) (f d) ↔ Cross (g a) (g b) (g c) (g d) := and_congr left right
  by_cases h₀ : Cross (f a) (f b) (f c) (f d)
  · simp [bit, h₀, eq.mp h₀]
  · simp [bit, h₀, mt eq.mpr h₀]

theorem count_eq {f g : Place l m n} (h : Stable f g) : count f = count g := by
  unfold count
  dsimp only
  repeat' apply congrArg₂ Nat.add
  all_goals
    first | unfold block₂ | unfold block₃
    refine Finset.sum_congr rfl ?_
    intro p hp
    have h₁ := (Finset.mem_filter.mp hp).2.ne
    refine Finset.sum_congr rfl ?_
    intro q hq
    try have h₂ := (Finset.mem_filter.mp hq).2.ne
    apply congrArg₂ Nat.add <;> apply bit_eq h <;> simp_all [color,ne_comm]

def genericRect (l m n : ℕ) : ℕ :=
  sInf {k | ∃ f : Place l m n, Valid f ∧ General f ∧ count f = k}

theorem perturb {f : Place l m n} (hf : Valid f) :
    ∃ g : Place l m n, Valid g ∧ General g ∧ count g = count f := by
  obtain ⟨U, hs, hu, hx⟩ := mem_nhds_iff.mp (stable_near hf)
  obtain ⟨g, hg, hgen⟩ := (dense_general l m n).inter_open_nonempty U hu ⟨f,hx⟩
  obtain ⟨inj,st⟩ := hs hg
  exact ⟨g,valid_of_stable inj st,hgen,(count_eq st).symm⟩

theorem genericRect_eq (l m n : ℕ) : genericRect l m n = rect l m n := by
  unfold genericRect rect
  congr 1
  ext k
  constructor
  · rintro ⟨f,h,_,rfl⟩
    exact ⟨f,h,rfl⟩
  · rintro ⟨f,h,rfl⟩
    exact perturb h

theorem genericRect_le (l m n : ℕ) :
    genericRect l m n ≤ Harborth.MainConjecture.H l m n :=
  (genericRect_eq l m n).trans_le (rect_le l m n)

#print axioms genericRect_le
end
end Harborth.Upper
