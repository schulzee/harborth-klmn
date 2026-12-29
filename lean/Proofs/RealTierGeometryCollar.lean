import RealTierGeometryRay

/-! Card 223, Proposition 1. Explicit paths of one collar rectangle,
in local row order. Reversing this order gives the odd block rule. -/
namespace Harborth.EvenStage.RealTierGeometry.Collar
open Harborth.Upper
noncomputable section
set_option maxHeartbeats 950000

abbrev Offset := Set.Ioo (0:ℝ) 1

def row (p : ℕ) : ℝ := 4*p+4

def height (p : ℕ) (s : Offset) : ℝ := row p - s.val + 1

def branch (H : ℝ) (p : ℕ) (s : ℝ) : Set Point :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ H ∧ z.1 = row p + s * min z.2 1}

def north (H : ℝ) (p : ℕ) (s : Offset) := branch H p s.val

def roof (h : ℝ) : Set Point := {z | z.2 = h ∧ -h ≤ z.1 ∧ z.1 ≤ h-1}

def west (h : ℝ) : Set Point := {z | z.1 = -h ∧ -1 ≤ z.2 ∧ z.2 ≤ h}

def south (p : ℕ) (s : Offset) :=
  branch (height p s) p (-s.val) ∪ roof (height p s) ∪ west (height p s)

variable {p q : ℕ} {s t : Offset} {H G : ℝ} {z : Point}

lemma floor_row (p : ℕ) : 4 ≤ row p := by unfold row; linarith [Nat.cast_nonneg (α:=ℝ) p]
lemma high (p : ℕ) (s : Offset) : 1 < height p s := by
  unfold height; linarith [s.property.2,floor_row p]
lemma gap (h : p < q) : row p + 4 ≤ row q := by
  have e : (p:ℝ)+1 ≤ q := by exact_mod_cast h
  unfold row; linarith

lemma bounds {s : ℝ} (h : z ∈ branch H p s) (hs : -1 < s ∧ s < 1) :
    row p-1 < z.1 ∧ z.1 < row p+1 := by
  obtain ⟨a,b,c⟩ := h
  have l : 0 ≤ min z.2 1 := le_min a zero_le_one
  have r : min z.2 1 ≤ 1 := min_le_right _ _
  constructor <;> nlinarith [hs.1,hs.2]

lemma positive {s : ℝ} (h : z ∈ branch H p s) (hs : -1 < s ∧ s < 1) : 0 < z.1 := by
  linarith [(bounds h hs).1,floor_row p]

lemma branches {u v : ℝ} (h : z ∈ branch H p u) (k : z ∈ branch G q v)
    (hu : -1 < u ∧ u < 1) (hv : -1 < v ∧ v < 1) :
    p = q ∧ (u = v ∨ z = (row p,0)) := by
  obtain ⟨a,b⟩ := bounds h hu
  obtain ⟨c,d⟩ := bounds k hv
  have eq : p = q := by
    rcases lt_trichotomy p q with l|e|g
    · linarith [gap l]
    · exact e
    linarith [gap g]
  subst q
  refine ⟨rfl,?_⟩
  obtain ⟨a',b',c'⟩ := h
  have e := add_left_cancel (c'.symm.trans k.2.2)
  by_cases z0 : z.2 = 0
  · right; exact Prod.ext (by simpa [z0] using c') z0
  exact .inl (mul_right_cancel₀ (ne_of_gt (lt_min (lt_of_le_of_ne a' (Ne.symm z0)) zero_lt_one)) e)

lemma sign (s : Offset) : -1 < s.val ∧ s.val < 1 := ⟨by linarith [s.property.1],s.property.2⟩
lemma nsign (s : Offset) : -1 < -s.val ∧ -s.val < 1 := by
  constructor <;> linarith [s.property.1,s.property.2]

theorem north_south (top : height q t ≤ H) :
    z ∈ north H p s ∩ south q t ↔
      (p = q ∧ z = (row p,0)) ∨ (p < q ∧ z = (row p+s.val,height q t)) := by
  constructor
  · rintro ⟨a,(b|b)|b⟩
    · obtain ⟨e,c⟩ := branches a b (sign s) (nsign t)
      exact .inl ⟨e,c.resolve_left (by linarith [s.property.1,t.property.1])⟩
    · obtain ⟨e,_,r⟩ := b
      have x : z.1 = row p+s.val := by
        simpa only [e,min_eq_right (high q t).le,mul_one] using a.2.2
      refine .inr ⟨?_,Prod.ext x e⟩
      unfold height at r
      rcases lt_trichotomy p q with l|eq|g
      · exact l
      · subst q; linarith [s.property.1,t.property.1]
      linarith [s.property.1,t.property.1,gap g]
    have := positive a (sign s)
    linarith [b.1,high q t]
  rintro (⟨rfl,rfl⟩|⟨lt,rfl⟩)
  · have h := high p t
    exact ⟨⟨le_rfl,by linarith,by simp⟩,.inl (.inl ⟨le_rfl,by linarith,by simp⟩)⟩
  refine ⟨⟨by linarith [high q t],top,by simp [min_eq_right (high q t).le]⟩,.inl (.inr ⟨rfl,?_,?_⟩)⟩
  · change -height q t ≤ row p+s.val
    linarith [high q t,floor_row p,s.property.1]
  change row p+s.val ≤ height q t-1
  unfold height; linarith [gap lt,s.property.2,t.property.2]

#print axioms north_south
end
end Harborth.EvenStage.RealTierGeometry.Collar
