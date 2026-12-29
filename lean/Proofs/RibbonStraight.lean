import RibbonGeometry
import UpperSegments

/-! Single-piece real straight edges. The vertical coordinate is the affine
graph over the projection onto the horizontal axis, for either traversal
direction. The key gives the clockwise order starting at the upward ray. -/
namespace Harborth.Ribbon.Straight

noncomputable section
open Segment
variable {p q r s : Point}

def slope (p q : Point) := (q.2-p.2)/(q.1-p.1)

/-- Vertical pairs do not appear in the statements below. -/
def seg (p q : Point) : Segment :=
  if h : p.1 ≠ q.1 then
    ⟨min p.1 q.1, max p.1 q.1, slope p q, p.2 - slope p q * p.1, min_lt_max.mpr h⟩
  else ⟨0,1,0,0,by norm_num⟩

def key (p q : Point) : ℕ ×ₗ ℝ :=
  toLex (if p.1 < q.1 then 0 else 1, -slope p q)

theorem slope_mul (hpq : p.1 ≠ q.1) :
    slope p q * (q.1-p.1) = q.2-p.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)

theorem flip (hpq : p.1 ≠ q.1) : seg p q = seg q p := by
  have flipSlope : slope q p = slope p q := by
    unfold slope
    rw [← neg_sub q.2 p.2,← neg_sub q.1 p.1,neg_div_neg_eq]
  have flipB : q.2 - slope p q * q.1 = p.2 - slope p q * p.1 := by
    linear_combination -(slope_mul hpq)
  simp [seg,hpq,hpq.symm,flipSlope,flipB,min_comm q.1 p.1,max_comm q.1 p.1]

theorem forward (h : p.1 < q.1) :
    (seg p q).left = p ∧ (seg p q).right = q := by
  simp only [left,right,seg,dif_pos h.ne,min_eq_left h.le,max_eq_right h.le,y]
  constructor <;> apply Prod.ext <;> dsimp
  · ring
  · linear_combination slope_mul h.ne

theorem endpoints (hpq : p.1 ≠ q.1) :
    ((seg p q).left = p ∧ (seg p q).right = q) ∨
    ((seg p q).right = p ∧ (seg p q).left = q) := by
  rcases hpq.lt_or_gt with h|h
  · exact .inl (forward h)
  · rw [flip hpq]; exact .inr (forward h).symm

theorem walk (hpq : p.1 ≠ q.1) : Walk p q [seg p q] :=
  .cons (endpoints hpq) (.nil _)

theorem slope_ne (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (a : Upper.det p q r ≠ 0) :
    slope p q ≠ slope p r := by
  intro eq
  apply a
  unfold Upper.det
  rw [← slope_mul hpq,← slope_mul hpr,eq]
  ring

theorem key_ne (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (_hqr : q.1 ≠ r.1)
    (a : Upper.det p q r ≠ 0) : key p q ≠ key p r := by
  intro eq
  have e := congrArg (fun k : ℕ ×ₗ ℝ => (ofLex k).2) eq
  exact slope_ne hpq hpr a (neg_inj.mp e)

theorem singleton {e f : Segment} {b : Bool} (h : Joint e f b) : Pair [e] [f] b := by
  exact Pair.meet (as:=[]) (bs:=[]) (cs:=[]) (ds:=[]) (.inl h) (by simp [Apart]) (by simp [Apart])

theorem backward (h : q.1 < p.1) :
    (seg p q).right = p ∧ (seg p q).left = q := by
  rw [flip h.ne']
  exact (forward h).symm

theorem shared (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1)
    (a : Upper.det p q r ≠ 0) : Pair [seg p q] [seg p r] (decide (key p q < key p r)) := by
  have hs : (seg p q).slope ≠ (seg p r).slope := by
    simpa [seg,hpq,hpr] using slope_ne hpq hpr a
  apply singleton
  rcases hpq.lt_or_gt with u|u <;> rcases hpr.lt_or_gt with v|v
  · have h := Joint.right ((forward u).1.trans (forward v).1.symm)
      (by simp [seg,hpq,hpr,max_eq_right u.le,max_eq_right v.le,hqr]) hs
    simpa [key,Prod.Lex.toLex_lt_toLex,u,v,seg,hpq,hpr] using h
  · have h := Joint.first ((forward u).1.trans (backward v).1.symm)
    simpa [key,Prod.Lex.toLex_lt_toLex,u,v.not_gt] using h
  · have h := Joint.second ((backward u).1.trans (forward v).1.symm)
    simpa [key,Prod.Lex.toLex_lt_toLex,u.not_gt,v] using h
  · have h := Joint.left ((backward u).1.trans (backward v).1.symm)
      (by simp [seg,hpq,hpr,min_eq_right u.le,min_eq_right v.le,hqr]) hs
    simpa [key,Prod.Lex.toLex_lt_toLex,u.not_gt,v.not_gt,seg,hpq,hpr] using h

theorem at_first (hpq : p.1 ≠ q.1) : (seg p q).y p.1 = p.2 := by
  simp only [y,seg,dif_pos hpq]
  ring

theorem at_last (hpq : p.1 ≠ q.1) : (seg p q).y q.1 = q.2 := by
  rw [flip hpq]
  exact at_first hpq.symm

theorem off (hpq : p.1 ≠ q.1) (a : Upper.det p q r ≠ 0) : (seg p q).y r.1 ≠ r.2 := by
  intro eq
  simp only [y,seg,dif_pos hpq] at eq
  apply a
  unfold Upper.det
  rw [← slope_mul hpq, ← eq]
  ring

theorem eitherEnd (hpq : p.1 ≠ q.1) :
    ((seg p q).l = p.1 ∨ (seg p q).l = q.1) ∧
    ((seg p q).r = p.1 ∨ (seg p q).r = q.1) := by
  simp only [seg,dif_pos hpq]
  exact ⟨min_choice _ _,max_choice _ _⟩

theorem separated (hpq : p.1 ≠ q.1) (hrs : r.1 ≠ s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (a : Upper.det p q r ≠ 0) (b : Upper.det p q s ≠ 0)
    (c : Upper.det r s p ≠ 0) (d : Upper.det r s q ≠ 0) :
    Separate (seg p q) (seg r s) := by
  have sep {x y : ℝ} (hx : x = p.1 ∨ x = q.1) (hy : y = r.1 ∨ y = s.1) : x ≠ y := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption
  have h {x : ℝ} (e : x = p.1 ∨ x = q.1 ∨ x = r.1 ∨ x = s.1) :
      (seg p q).y x ≠ (seg r s).y x := by
    rcases e with rfl|rfl|rfl|rfl
    · rw [at_first hpq]; exact (off hrs c).symm
    · rw [at_last hpq]; exact (off hrs d).symm
    · rw [at_first hrs]; exact off hpq a
    · rw [at_last hrs]; exact off hpq b
  obtain ⟨u,v⟩ := eitherEnd hpq
  obtain ⟨u',v'⟩ := eitherEnd hrs
  refine ⟨sep u u',sep v v',sep u v',sep v u',fun _ => h ?_,fun _ => h ?_⟩
  · unfold lo
    rcases max_choice (seg p q).l (seg r s).l with w|w <;> rw [w] <;> tauto
  · unfold hi
    rcases min_choice (seg p q).r (seg r s).r with w|w <;> rw [w] <;> tauto

theorem at_line (hpq : p.1 ≠ q.1) (t : ℝ) (a : 0 < t) (b : t < 1) :
    let x := (Upper.line p q t).1
    ((seg p q).l < x ∧ x < (seg p q).r) ∧ (seg p q).y x = (Upper.line p q t).2 := by
  simp only [Upper.line,seg,dif_pos hpq,y]
  constructor
  · rcases hpq.lt_or_gt with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      constructor <;> nlinarith
    · rw [min_eq_right h.le,max_eq_left h.le]
      constructor <;> nlinarith
  · linear_combination t * slope_mul hpq

theorem get_line (hpq : p.1 ≠ q.1) {x : ℝ} (h : (seg p q).l < x ∧ x < (seg p q).r) :
    ∃ t, 0 < t ∧ t < 1 ∧ Upper.line p q t = (x, (seg p q).y x) := by
  let t := (x-p.1)/(q.1-p.1)
  simp only [seg,dif_pos hpq] at h
  have ht : 0 < t ∧ t < 1 := by
    unfold t
    rcases hpq.lt_or_gt with u|u
    · rw [min_eq_left u.le,max_eq_right u.le] at h
      exact ⟨div_pos (sub_pos.mpr h.1) (sub_pos.mpr u),
        (div_lt_one (sub_pos.mpr u)).mpr (by linarith [h.2])⟩
    · rw [min_eq_right u.le,max_eq_left u.le] at h
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr h.2) (sub_neg.mpr u),
        (div_lt_iff_of_neg (sub_neg.mpr u)).mpr (by linarith [h.1])⟩
  have hx : (Upper.line p q t).1 = x := by
    simp only [Upper.line,t]
    have ne := sub_ne_zero.mpr hpq.symm
    field_simp
    ring
  refine ⟨t,ht.1,ht.2,Prod.ext hx ?_⟩
  have yy := (at_line hpq t ht.1 ht.2).2
  rw [hx] at yy
  exact yy.symm

theorem cross_iff (hpq : p.1 ≠ q.1) (hrs : r.1 ≠ s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (a : Upper.det p q r ≠ 0) (b : Upper.det p q s ≠ 0)
    (c : Upper.det r s p ≠ 0) (d : Upper.det r s q ≠ 0) :
    Segment.Cross (seg p q) (seg r s) ↔ Upper.Cross p q r s := by
  rw [cross_iff_proper,← Upper.meet_iff c a]
  constructor
  · rintro ⟨x,h,k,eq,_⟩
    obtain ⟨t,t₁,t₂,et⟩ := get_line hpq h
    obtain ⟨u,u₁,u₂,eu⟩ := get_line hrs k
    exact ⟨t,u,t₁,t₂,u₁,u₂,by rw [et,eu,eq]⟩
  · rintro ⟨t,u,t₁,t₂,u₁,u₂,eq⟩
    have h := at_line hpq t t₁ t₂
    have k := at_line hrs u u₁ u₂
    rw [← eq] at k
    have e := h.2.trans k.2.symm
    refine ⟨_,h.1,k.1,e,?_⟩
    intro ns
    have w := separated hpq hrs hpr hps hqr hqs a b c d
    have ov : lo (seg p q) (seg r s) < hi (seg p q) (seg r s) :=
      (max_lt h.1.1 k.1.1).trans (lt_min h.1.2 k.1.2)
    apply w.start ov
    unfold y at *
    rw [ns] at e ⊢
    exact congrArg _ (add_left_cancel e)

open Classical in
theorem independent (hpq : p.1 ≠ q.1) (hrs : r.1 ≠ s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (a : Upper.det p q r ≠ 0) (b : Upper.det p q s ≠ 0)
    (c : Upper.det r s p ≠ 0) (d : Upper.det r s q ≠ 0) :
    Pair [seg p q] [seg r s] (decide (Upper.Cross p q r s)) := by
  have eq := cross_iff hpq hrs hpr hps hqr hqs a b c d
  have h := separated hpq hrs hpr hps hqr hqs a b c d
  by_cases hit : Upper.Cross p q r s
  · exact Pair.meet (as:=[]) (bs:=[]) (cs:=[]) (ds:=[]) (.inr ⟨h,eq.mpr hit,decide_eq_true hit⟩)
       (by simp [Apart]) (by simp [Apart])
  · rw [decide_eq_false hit]
    apply Pair.apart
    simpa [Apart] using (show Clear (seg p q) (seg r s) from ⟨h,mt eq.mp hit⟩)

#print axioms independent
#print axioms shared
end
end Harborth.Ribbon.Straight
