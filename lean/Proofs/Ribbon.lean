import Mathlib.Tactic

/-! A horizontal sweep proof of the ribbon identity (K2mn, Lemma 2.1).

Every nonvertical straight piece is the graph of an affine function on a
closed x-interval. The two endpoints of a pair's common x-interval record
the vertical order, with a correction at the shared right endpoint. This
gives a direct telescoping proof for polygonal chains, in any characteristic
two field. The cut direction for the clockwise order is vertically upward.
-/
namespace Harborth.Ribbon

open Finset
noncomputable section
abbrev Point := ℝ × ℝ

structure Segment where
  l : ℝ
  r : ℝ
  slope : ℝ
  intercept : ℝ
  lt : l < r

namespace Segment
def y (s : Segment) (x : ℝ) := s.slope * x + s.intercept
def left (s : Segment) : Point := (s.l,s.y s.l)
def right (s : Segment) : Point := (s.r,s.y s.r)

variable (K : Type) [Field K]

/-- First endpoint potential. A right endpoint counts; a left endpoint does not. -/
def above (p : Point) (s : Segment) : K :=
  if p.1 = s.r ∨ (s.l < p.1 ∧ p.1 < s.r ∧ s.y p.1 < p.2) then 1 else 0

def below (p : Point) (s : Segment) : K :=
  if s.l < p.1 ∧ p.1 < s.r ∧ p.2 < s.y p.1 then 1 else 0

def score (e f : Segment) : K :=
  (above K e.left f + below K f.left e) + (above K e.right f + below K f.right e)

def lo (e f : Segment) := max e.l f.l
def hi (e f : Segment) := min e.r f.r

theorem start (e f : Segment) (h : lo e f < hi e f) :
    above K e.left f + below K f.left e =
    if e.l ≠ f.l ∧ f.y (lo e f) < e.y (lo e f) then 1 else 0 := by
  unfold lo hi at *
  obtain ⟨⟨_, h₂⟩, h₁,_⟩ := (show (e.l < e.r ∧ f.l < e.r) ∧ (e.l < f.r ∧ f.l < f.r) from
    by simpa only [max_lt_iff,lt_min_iff] using h)
  rcases lt_trichotomy e.l f.l with a|a|a
  · simp [above,below,left,h₁.ne,a,a.not_gt,h₂,max_eq_right a.le,a.ne]
  · simp [above,below,left,f.lt.ne,a]
  · simp [above,below,left,h₁.ne,a,a.not_gt,h₁,max_eq_left a.le,a.ne']

theorem finish (e f : Segment) (h : lo e f < hi e f) :
    above K e.right f + below K f.right e =
    if e.r = f.r ∨ f.y (hi e f) < e.y (hi e f) then 1 else 0 := by
  unfold lo hi at *
  obtain ⟨⟨_, h₂⟩, h₁,_⟩ := (show (e.l < e.r ∧ f.l < e.r) ∧ (e.l < f.r ∧ f.l < f.r) from
    by simpa only [max_lt_iff,lt_min_iff] using h)
  rcases lt_trichotomy e.r f.r with a|a|a
  · simp [above,below,right,a,a.not_gt,h₂,min_eq_left a.le,a.ne]
  · simp [above,below,right,a]
  · simp [above,below,right,a,a.not_gt,h₁,min_eq_right a.le,a.ne']

theorem disjoint (e f : Segment) (h : ¬ lo e f < hi e f) :
    score K e f = if e.l = f.r then 1 else 0 := by
  simp only [lo,hi,max_lt_iff,lt_min_iff,e.lt,f.lt,true_and,and_true] at h
  have el := e.lt
  have fl := f.lt
  by_cases a : e.l < f.r
  · have b : e.r ≤ f.l := le_of_not_gt (fun x => h ⟨x,a⟩)
    simp [score,above,below,left,right,a.ne,not_lt.mpr b,
      (b.trans_lt fl).ne,not_lt.mpr (el.le.trans b),not_lt.mpr (b.trans fl.le)]
  · have b := le_of_not_gt a
    simp [score,above,below,left,right,a,(b.trans_lt el).ne',
      not_lt.mpr (fl.le.trans b),not_lt.mpr (b.trans el.le)]

variable [CharP K 2]

theorem twice (a : K) : a + a = 0 := by
  rw [← two_mul, show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]
  exact zero_mul _

/-- A proper crossing is a reversal of strict vertical order between the
    ends of the common horizontal interval. -/
def Cross (e f : Segment) : Prop :=
  lo e f < hi e f ∧
  ((e.y (lo e f) < f.y (lo e f) ∧ f.y (hi e f) < e.y (hi e f)) ∨
   (f.y (lo e f) < e.y (lo e f) ∧ e.y (hi e f) < f.y (hi e f)))

/-- Independent pieces have distinct endpoint abscissas and no endpoint
    on the other piece. -/
structure Separate (e f : Segment) : Prop where
  ll : e.l ≠ f.l
  rr : e.r ≠ f.r
  lr : e.l ≠ f.r
  rl : e.r ≠ f.l
  start : lo e f < hi e f → e.y (lo e f) ≠ f.y (lo e f)
  finish : lo e f < hi e f → e.y (hi e f) ≠ f.y (hi e f)

open Classical in
theorem crossing {e f : Segment} (s : Separate e f) :
    score K e f = if Cross e f then 1 else 0 := by
  by_cases h : lo e f < hi e f
  · rw [score,start K e f h,finish K e f h]
    rcases (s.start h).lt_or_gt with a|a <;>
      rcases (s.finish h).lt_or_gt with b|b <;>
      simp [Cross,h,a,b,a.not_gt,b.not_gt,s.ll,s.rr,twice]
  · rw [disjoint K e f h]
    simp [Cross,h,s.lr]

omit [CharP K 2] in
theorem commonLeft {e f : Segment} (p : e.left = f.left) (hr : e.r ≠ f.r) :
    score K e f = if f.slope < e.slope then 1 else 0 := by
  obtain ⟨a,b⟩ := Prod.mk.inj p
  have h : lo e f < hi e f := by
    simp only [lo,hi,a,max_self,lt_min_iff]
    exact ⟨a ▸ e.lt,f.lt⟩
  rw [score,start K e f h,finish K e f h]
  have hx : e.l < hi e f := lt_of_le_of_lt (le_max_left _ _) h
  have iff : f.y (hi e f) < e.y (hi e f) ↔ f.slope < e.slope := by
    have eq : e.y (hi e f) - f.y (hi e f) = (e.slope - f.slope) * (hi e f - e.l) := by
      unfold y at *
      rw [← a] at b
      linear_combination b
    rw [← sub_pos,eq,mul_pos_iff_of_pos_right (sub_pos.mpr hx),sub_pos]
  simp [iff,hr,a]

theorem commonRight {e f : Segment} (p : e.right = f.right) (hl : e.l ≠ f.l) (hs : e.slope ≠ f.slope) :
    score K e f = if f.slope < e.slope then 1 else 0 := by
  obtain ⟨a,b⟩ := Prod.mk.inj p
  have h : lo e f < hi e f := by
    simp only [lo,hi,a,min_self,max_lt_iff]
    exact ⟨a ▸ e.lt,f.lt⟩
  rw [score,start K e f h,finish K e f h]
  have hx : lo e f < e.r := lt_of_lt_of_le h (min_le_left _ _)
  have iff : f.y (lo e f) < e.y (lo e f) ↔ e.slope < f.slope := by
    have eq : e.y (lo e f) - f.y (lo e f) = (f.slope - e.slope) * (e.r - lo e f) := by
      unfold y at *
      rw [← a] at b
      linear_combination b
    rw [← sub_pos,eq,mul_pos_iff_of_pos_right (sub_pos.mpr hx),sub_pos]
  rcases hs.lt_or_gt with h'|h' <;> simp [iff,hl,a,h',h'.not_gt,twice]

omit [CharP K 2] in
theorem rightRayFirst {e f : Segment} (p : e.left = f.right) :
    score K e f = 1 := by
  obtain ⟨a,_⟩ := Prod.mk.inj p
  rw [disjoint K e f (by unfold lo hi; exact not_lt_of_ge ((min_le_right _ _).trans
    (a ▸ le_max_left _ _)))]
  simp [a]

omit [CharP K 2] in
theorem leftRayLast {e f : Segment} (p : e.right = f.left) :
    score K e f = 0 := by
  obtain ⟨a,_⟩ := Prod.mk.inj p
  have b := (e.lt.trans (a ▸ f.lt)).ne
  rw [disjoint K e f (by unfold lo hi; exact not_lt_of_ge ((min_le_left _ _).trans
    (a ▸ le_max_right _ _)))]
  simp [b]

omit [CharP K 2] in
theorem diagonal (e : Segment) : score K e e = 1 := by
  simp [score, above, below, left, right, e.lt.ne]

end Segment

/-- An unoriented list of pieces traversed from a to b. Either orientation
    is allowed for each individual straight piece. -/
inductive Walk : Point → Point → List Segment → Prop
| nil (a : Point) : Walk a a []
| cons {a b c : Point} {s : Segment} {ss : List Segment}
    (side : (s.left = a ∧ s.right = b) ∨ (s.right = a ∧ s.left = b))
    (tail : Walk b c ss) : Walk a c (s :: ss)

variable {K : Type} [Field K] [CharP K 2]

theorem Walk.telescope {a b ss} (h : Walk a b ss) (w : Point → K) :
    (ss.map (fun s => w s.left + w s.right)).sum = w a + w b := by
  induction h with
  | nil => exact (Segment.twice K _).symm
  | @cons a b c s ss side _ ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have e : w s.left + w s.right = w a + w b := by
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [e, add_assoc, ← add_assoc (w b), Segment.twice, zero_add]

variable (K)
def interaction (ss tt : List Segment) : K :=
  (ss.map fun s => (tt.map fun t => Segment.score K s t).sum).sum

def potA (p : Point) (ss : List Segment) : K := (ss.map (Segment.above K p)).sum
def potB (p : Point) (ss : List Segment) : K := (ss.map (Segment.below K p)).sum

omit [CharP K 2] in
theorem mapSum (ss : List Segment) (f g : Segment → K) :
    (ss.map (fun s => f s + g s)).sum = (ss.map f).sum + (ss.map g).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem telescopeBoth {a b c d ss tt} (h : Walk a b ss) (g : Walk c d tt) :
    interaction K ss tt = (potA K a tt + potA K b tt) + (potB K c ss + potB K d ss) := by
  have one (s : Segment) :
      (tt.map fun t => Segment.score K s t).sum =
      (potA K s.left tt + potA K s.right tt) +
      (Segment.below K c s + Segment.below K d s) := by
    rw [← g.telescope (fun x => Segment.below K x s)]
    unfold potA
    rw [← mapSum, ← mapSum]
    congr 2
    funext t
    unfold Segment.score
    abel
  unfold interaction
  simp_rw [one]
  rw [mapSum, h.telescope (fun p => potA K p tt), mapSum]
  rfl

variable {K} {V E : Type} [Fintype E] [DecidableEq V]
def cycle (src dst : E → V) (z : E → K) : Prop :=
  ∀ v, (∑ e, if src e = v then z e else 0) + (∑ e, if dst e = v then z e else 0) = 0

variable [Fintype V]

omit [CharP K 2] in
theorem annihilate {src dst : E → V} {z : E → K} (h : cycle src dst z) (w : V → K) :
    ∑ e, z e * (w (src e) + w (dst e)) = 0 := by
  have a : ∑ v, ((∑ e, if src e = v then z e else 0) +
      (∑ e, if dst e = v then z e else 0)) * w v = 0 := by simp [h _]
  simp only [add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul] at a
  rw [sum_comm,sum_comm
    (f := fun (v : V) (e : E) => if dst e = v then z e * w v else 0)] at a
  simpa [mul_add,sum_add_distrib] using a

/-- Every array of edge-pair coefficients with cycle rows and cycle columns
    contracts to zero against the actual polygonal sweep pairing. -/
theorem contraction {src dst : E → V} (pos : V → Point) (pieces : E → List Segment)
    (paths : ∀ e, Walk (pos (src e)) (pos (dst e)) (pieces e))
    (Ψ : E → E → K) (rows : ∀ e, cycle src dst (Ψ e))
    (cols : ∀ f, cycle src dst (fun e => Ψ e f)) :
    ∑ e, ∑ f, Ψ e f * interaction K (pieces e) (pieces f) = 0 := by
  simp_rw [fun e f => telescopeBoth K (paths e) (paths f)]
  have A (f : E) := annihilate (cols f) (fun v => potA K (pos v) (pieces f))
  have B (e : E) := annihilate (rows e) (fun v => potB K (pos v) (pieces e))
  have split (x y : E → E → K) :
      (∑ e, ∑ f, Ψ e f * (x e f + y e f)) =
      (∑ f, ∑ e, Ψ e f * x e f) + (∑ e, ∑ f, Ψ e f * y e f) := by
    simp only [mul_add,sum_add_distrib]
    rw [sum_comm]
  rw [split]
  simp only [A,B,sum_const_zero,add_zero]


namespace Segment

/-- Clockwise precedence from an upward cut. The right-going rays occur
    first, then the left-going rays. On either side the slopes decrease. -/
inductive Joint (e f : Segment) : Bool → Prop
  | right (p : e.left = f.left) (a : e.r ≠ f.r) (b : e.slope ≠ f.slope) :
      Joint e f (decide (f.slope < e.slope))
  | left (p : e.right = f.right) (a : e.l ≠ f.l) (b : e.slope ≠ f.slope) :
      Joint e f (decide (f.slope < e.slope))
  | first (p : e.left = f.right) : Joint e f true
  | second (p : e.right = f.left) : Joint e f false

theorem Joint.symm {e f : Segment} {v} (h : Joint e f v) : Joint f e (!v) := by
  cases h with
  | right p a b =>
    convert Joint.right p.symm a.symm b.symm using 1
    rcases b.lt_or_gt with h|h <;> simp [h,h.not_gt]
  | left p a b =>
    convert Joint.left p.symm a.symm b.symm using 1
    rcases b.lt_or_gt with h|h <;> simp [h,h.not_gt]
  | first p => exact Joint.second p.symm
  | second p => exact Joint.first p.symm

variable (K)
theorem Joint.value {e f : Segment} {v} (h : Joint e f v) :
    score K e f = if v then 1 else 0 := by
  cases h with
  | right p a _ => simp [commonLeft K p a]
  | left p a b => simp [commonRight K p a b]
  | first p => exact rightRayFirst K p
  | second p => exact leftRayLast K p

/-- Two pieces which share neither a joint nor a crossing. -/
def Clear (e f : Segment) := Separate e f ∧ ¬Cross e f

theorem Clear.symm {e f : Segment} (h : Clear e f) : Clear f e := by
  have a : lo f e = lo e f := max_comm _ _
  have b : hi f e = hi e f := min_comm _ _
  refine ⟨⟨h.1.ll.symm, h.1.rr.symm,h.1.rl.symm,h.1.lr.symm,?_,?_⟩,?_⟩
  · rw [a,b]; exact fun t => (h.1.start t).symm
  · rw [a,b]; exact fun t => (h.1.finish t).symm
  · unfold Cross
    rw [a,b,or_comm]
    exact h.2

theorem Clear.value {e f : Segment} (h : Clear e f) : score K e f = 0 := by
  rw [crossing K h.1,if_neg h.2]

end Segment

open Segment

/-- A simple path: successive pieces share a joint, and all non-successive
    pieces are separate and do not cross. The endpoint data are in Walk. -/
inductive Simple : List Segment → Prop
| single (s : Segment) : Simple [s]
| step {s t : Segment} {ts} {b : Bool} (meet : Joint s t b)
    (rest : ∀ u ∈ ts, Clear s u) (tail : Simple (t::ts)) : Simple (s::t::ts)

def Apart (ss tt : List Segment) := ∀ s ∈ ss, ∀ t ∈ tt, Clear s t

/-- The bit for two paths in a good drawing. It is one on the diagonal.
    Distinct edges have at most one contact, either a transverse crossing
    or a common endpoint, and all other pairs of pieces are apart. -/
inductive Pair : List Segment → List Segment → Bool → Prop
| diag {ss} (p : Simple ss) : Pair ss ss true
| apart {ss tt} (p : Apart ss tt) : Pair ss tt false
| meet {as bs cs ds : List Segment} {s t : Segment} {b : Bool}
    (contact : Joint s t b ∨ (Separate s t ∧ Cross s t ∧ b = true))
    (clear : Apart (as ++ bs) (cs ++ t :: ds))
    (localClear : Apart [s] (cs ++ ds)) :
    Pair (as ++ s :: bs) (cs ++ t :: ds) b

variable (K)

omit [CharP K 2] in
theorem firstPiece (s : Segment) (ss tt : List Segment) :
    interaction K (s::ss) tt =
    (tt.map (score K s)).sum + interaction K ss tt := rfl

omit [CharP K 2] in
theorem secondPiece (t : Segment) (ss tt : List Segment) :
    interaction K ss (t::tt) =
    (ss.map (fun s => score K s t)).sum + interaction K ss tt := by
  unfold interaction
  simp only [List.map_cons,List.sum_cons]
  rw [mapSum]

theorem Simple.value {ss} (p : Simple ss) : interaction K ss ss = 1 := by
  induction p with
  | single s => simp [interaction,diagonal]
  | @step s t ts b meet rest tail ih =>
    rw [firstPiece,secondPiece K s (t::ts),ih]
    have a : (ts.map (score K s)).sum = 0 := by
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨u,h,rfl⟩ := List.mem_map.mp hx
        exact (rest u h).value K
    have d : (ts.map (fun u => score K u s)).sum = 0 := by
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨u,h,rfl⟩ := List.mem_map.mp hx
        exact (rest u h).symm.value K
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons,diagonal,meet.value K,meet.symm.value K,a,d]
    cases b <;> simp [twice]


theorem Apart.value {ss tt} (h : Apart ss tt) : interaction K ss tt = 0 := by
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  refine List.sum_eq_zero ?_
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  exact (h s hs t ht).value K

theorem Pair.value {ss tt b} (p : Pair ss tt b) :
    interaction K ss tt = if b then 1 else 0 := by
  cases p with
  | diag h => exact h.value K
  | apart h => exact h.value K
  | @meet as bs cs ds s t b contact clear localClear =>
    have first (a b c : List Segment) (u : Segment) :
        interaction K (a ++ u::b) c =
        (c.map (score K u)).sum + interaction K (a ++ b) c := by
      simp only [interaction,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      abel
    have one : ((cs ++ ds).map (score K s)).sum = 0 := by
      simpa [interaction] using localClear.value K
    have second : ((cs ++ t :: ds).map (score K s)).sum = score K s t := by
      rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_left_comm,
        ← List.sum_append,← List.map_append,one,add_zero]
    rw [first,clear.value K,add_zero,second]
    rcases contact with h|⟨h,h',rfl⟩
    · exact h.value K
    · rw [crossing K h,if_pos h']; rfl

variable {K}
/-- Ribbon pairing lemma for regular planar polygonal drawings, with bit
    values specified geometrically by Pair. No choice of perturbation or
    decomposition of the tensor into simple tensors is needed. -/
theorem ribbon {src dst : E → V} (pos : V → Point) (pieces : E → List Segment)
    (paths : ∀ e, Walk (pos (src e)) (pos (dst e)) (pieces e))
    (R : E → E → Bool) (good : ∀ e f, Pair (pieces e) (pieces f) (R e f))
    (Ψ : E → E → K) (rows : ∀ e, cycle src dst (Ψ e))
    (cols : ∀ f, cycle src dst (fun e => Ψ e f)) :
    ∑ e, ∑ f, Ψ e f * (if R e f then 1 else 0) = 0 := by
  simpa only [fun e f => (good e f).value K] using contraction pos pieces paths Ψ rows cols

#print axioms ribbon
end
end Harborth.Ribbon
