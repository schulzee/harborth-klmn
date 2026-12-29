import Even47CopyArcs

/-! L5.2, local geometry. Integer powers separate the horizontal
coordinates of successive copies enough to exclude triple crossings. -/
namespace Harborth.Even47.Copy
noncomputable section
variable {l m t : ℕ}
abbrev Port (l m : ℕ) := Fin l ⊕ Fin m

structure Layout (l m : ℕ) where
  o : Order l m
  i : ℕ
  last : i+(l+m)/2 ≤ l+m
  balanced : Balanced l m (leftPorts o i).card (rightPorts o i).card

theorem layout_exists (o : Order l m) : ∃ L : Layout l m, L.o = o := by
  obtain ⟨i,b,e⟩ := two_arcs o
  exact ⟨⟨o,i,b,e⟩,rfl⟩

namespace Layout
variable (L : Layout l m) {p q r : Port l m} {a b c : Fin t}

def top (p : Port l m) : Prop := side L.o L.i p
instance (p : Port l m) : Decidable (L.top p) := by unfold top; infer_instance

/-- Read clockwise starting at the first top port. -/
def rot (p : Port l m) : ℕ :=
  if (L.o p).val < L.i then l+m-L.i+(L.o p).val else (L.o p).val-L.i

theorem rot_lt (p : Port l m) : L.rot p < l+m := by
  have := L.last
  unfold rot
  split <;> omega

theorem rot_inj : Function.Injective L.rot := by
  intro p q e
  apply L.o.injective
  apply Fin.ext
  have := L.last
  unfold rot at e
  split_ifs at e <;> omega

theorem top_iff (p : Port l m) : L.top p ↔ L.rot p < (l+m)/2 := by
  have := L.last
  simp only [top,side,Finset.mem_Ico,rot]
  split <;> omega

/-- Left to right at the top, right to left at the bottom. -/
def slot (p : Port l m) := if L.top p then L.rot p else l+m-1-L.rot p

theorem slot_lt (p : Port l m) : L.slot p < l+m := by
  have := L.rot_lt p
  unfold slot
  split <;> omega

theorem slot_inj (h : L.top p ↔ L.top q) (e : L.slot p = L.slot q) : p = q := by
  apply L.rot_inj
  have := L.rot_lt p
  have := L.rot_lt q
  unfold slot at e
  split_ifs at e <;> first | omega | tauto

def base (l m : ℕ) : ℝ := (l:ℝ)+m+2
lemma base_gt (l m : ℕ) : 1 < base l m := by
  unfold base
  linarith [Nat.cast_nonneg (α:=ℝ) l, Nat.cast_nonneg (α:=ℝ) m]

def pos (a : Fin t) (s : ℝ) (p : Port l m) : ℝ × ℝ :=
  (base l m ^ a.val + s * base l m ^ t * (L.slot p:ℝ), if L.top p then s else -s)

def Hit (a b : Fin t) (p q : Port l m) : Prop :=
  (L.top p ↔ L.top q) ∧ ((a < b ∧ L.slot q < L.slot p) ∨ (b < a ∧ L.slot p < L.slot q))

lemma same_height {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (e : L.pos a s p = L.pos b u q) : (L.top p ↔ L.top q) ∧ s = u := by
  have h := congrArg Prod.snd e
  simp only [pos] at h
  split_ifs at h <;> first | exact ⟨by tauto, h⟩ | constructor <;> first | tauto | linarith

lemma shift (ab : a < b) :
    base l m ^ a.val < base l m ^ b.val := pow_lt_pow_right₀ (base_gt l m) ab

lemma inversion (ab : a < b) {s : ℝ} (hs : 0 < s)
    (e : L.pos a s p = L.pos b s q) : L.slot q < L.slot p := by
  have h := congrArg Prod.fst e
  simp only [pos] at h
  have hb : 0 < base l m := lt_trans zero_lt_one (base_gt _ _)
  by_contra! le
  have z : (L.slot p:ℝ) ≤ L.slot q := by exact_mod_cast le
  linarith only [h,shift (l:=l) (m:=m) ab,
    mul_le_mul_of_nonneg_left z (show 0 ≤ s*base l m^t by positivity)]

lemma hit_of_eq (ne : a ≠ b) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (e : L.pos a s p = L.pos b u q) : L.Hit a b p q ∧ s = u := by
  obtain ⟨top,rfl⟩ := L.same_height hs hu e
  refine ⟨⟨top,?_⟩,rfl⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact .inl ⟨h,L.inversion h hs e⟩
  exact .inr ⟨h,L.inversion h hs e.symm⟩

lemma meet (ab : a < b) (side : L.top p ↔ L.top q) (pq : L.slot q < L.slot p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ L.pos a s p = L.pos b s q := by
  have hb : 0 < base l m := lt_trans zero_lt_one (base_gt _ _)
  have g : 1 ≤ (L.slot p:ℝ) - L.slot q := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + L.slot q ≤ L.slot p by omega)
  have h := shift (l:=l) (m:=m) ab
  have h' : base l m ^ b.val < base l m ^ t := pow_lt_pow_right₀ (base_gt _ _) b.isLt
  have d : 0 < base l m ^ t * ((L.slot p:ℝ) - L.slot q) :=
    mul_pos (by positivity) (by linarith)
  refine ⟨(base l m ^ b.val-base l m ^ a.val)/(base l m ^ t*((L.slot p:ℝ)-L.slot q)),
    div_pos (by linarith) d,(div_lt_one d).mpr ?_,?_⟩
  · linarith only [h',pow_pos hb a.val,mul_le_mul_of_nonneg_left g (pow_pos hb t).le]
  apply Prod.ext
  · simp only [pos]
    field_simp
    ring
  simp only [pos,side]


theorem hit_iff (ne : a ≠ b) : L.Hit a b p q ↔
    ∃ s u : ℝ, 0 < s ∧ s < 1 ∧ 0 < u ∧ u < 1 ∧ L.pos a s p = L.pos b u q := by
  constructor
  · rintro ⟨side,⟨ab,pq⟩|⟨ba,qp⟩⟩
    · obtain ⟨s,hs,h,e⟩ := L.meet ab side pq
      exact ⟨s,s,hs,h,hs,h,e⟩
    obtain ⟨s,hs,h,e⟩ := L.meet ba side.symm qp
    exact ⟨s,s,hs,h,hs,h,e.symm⟩
  rintro ⟨s,u,hs,_,hu,_,e⟩
  exact (L.hit_of_eq ne hs hu e).1

theorem same_copy {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (e : L.pos a s p = L.pos a u q) : p = q ∧ s = u := by
  obtain ⟨h,rfl⟩ := L.same_height hs hu e
  refine ⟨L.slot_inj h ?_,rfl⟩
  have g := congrArg Prod.fst e
  simp only [pos,add_right_inj] at g
  have hb : 0 < base l m := lt_trans zero_lt_one (base_gt _ _)
  exact_mod_cast mul_left_cancel₀ (show s*base l m^t ≠ 0 by positivity) g

lemma unique_crossing (ne : a ≠ b) {s u : ℝ} (hs : 0 < s)
    (e : L.pos a s p = L.pos b s q) (f : L.pos a u p = L.pos b u q) : s = u := by
  have h : (L.slot p:ℝ) ≠ L.slot q := by
    rcases (L.hit_of_eq ne hs hs e).1.2 with ⟨_,h⟩|⟨_,h⟩
    · exact_mod_cast h.ne'
    exact_mod_cast h.ne
  have hb : 0 < base l m := lt_trans zero_lt_one (base_gt _ _)
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero t hb.ne') (sub_ne_zero.mpr h))
  have g := congrArg Prod.fst e
  have j := congrArg Prod.fst f
  simp only [pos] at g j
  linarith only [g,j]

theorem no_triple (ab : a < b) (bc : b < c) {s : ℝ} (hs : 0 < s)
    (e : L.pos a s p = L.pos b s q) (f : L.pos b s q = L.pos c s r) : False := by
  have hb : 0 < base l m := lt_trans zero_lt_one (base_gt _ _)
  have g : 1 + (L.slot q:ℝ) ≤ L.slot p := by
    have := L.inversion ab hs e
    exact_mod_cast (show 1 + L.slot q ≤ L.slot p by omega)
  have short : s*base l m^t < base l m^b.val := by
    have eq := congrArg Prod.fst e
    simp only [pos] at eq
    linarith only [eq,mul_le_mul_of_nonneg_left g (show 0 ≤ s*base l m^t by positivity),
      pow_pos hb a.val]
  have big : base l m^b.val * base l m ≤ base l m^c.val := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (base_gt _ _).le bc
  have width : 1+(L.slot q:ℝ) ≤ base l m := by
    unfold base
    have z : (L.slot q:ℝ) < (l:ℝ)+m := by exact_mod_cast L.slot_lt q
    linarith
  have eq := congrArg Prod.fst f
  simp only [pos] at eq
  have gq : (0:ℝ) < L.slot q := by exact_mod_cast Nat.zero_lt_of_lt (L.inversion bc hs f)
  linarith only [eq,big,mul_lt_mul_of_pos_right short gq,
    mul_le_mul_of_nonneg_left width (pow_pos hb b.val).le,
    show 0 ≤ s * base l m^t * (L.slot r:ℝ) by positivity]

#print axioms hit_iff
#print axioms same_copy
#print axioms unique_crossing
#print axioms no_triple
end Layout
end
end Harborth.Even47.Copy
