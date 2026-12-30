import Harborth.Statement
import Harborth.Drawings.Transport

/-!
# The index of a rectangle
The sum of the four transport bits on the sides of a rectangle (`index`). It is zero if the map has
no zero in the rectangle, it is additive for cuts, and it does not change in a homotopy without
zeros on the sides. Part of the proof of Lemma `lem:table`.
-/

namespace Harborth.Transport
noncomputable section
open Set

variable {a b c d s t : ℝ} {f g : Point → ℂ}

def index (f : Point → ℂ) (a b c d : ℝ) : Bit :=
  turn (fun x => f (x,c)) a b + turn (fun x => f (x,d)) a b +
  (turn (fun y => f (a,y)) c d + turn (fun y => f (b,y)) c d)

def Rim (a b c d x y : ℝ) : Prop :=
  x ∈ Icc a b ∧ y ∈ Icc c d ∧ (x = a ∨ x = b ∨ y = c ∨ y = d)

def Clear (f : Point → ℂ) (a b c d : ℝ) : Prop :=
  ∀ x y, Rim a b c d x y → f (x,y) ≠ 0

lemma index_zero (ab : a ≤ b) (cd : c ≤ d) (hf : Continuous f)
    (hn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, f (x,y) ≠ 0) :
    index f a b c d = 0 := by
  let p : Point → Point := fun v => (clip a b v.1,clip c d v.2)
  obtain ⟨u,hu,he⟩ := liftRoot (a,c) (hf.comp (show Continuous p by unfold p; fun_prop))
    (fun v => hn _ (clip_mem ab _) _ (clip_mem cd _))
  have e (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc c d) : u (x,y)^2 = f (x,y) := by
    simpa [p,clip_eq hx,clip_eq hy] using he (x,y)
  have n (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc c d) : u (x,y) ≠ 0 := by
    intro h; apply hn x hx y hy; rw [← e x hx y hy,h]; simp
  have hor (y) (hy : y ∈ Icc c d) : Lift (fun x => f (x,y)) a b (fun x => u (x,y)) :=
    ⟨by fun_prop,fun x hx => e x hx y hy,fun x hx => n x hx y hy⟩
  have ver (x) (hx : x ∈ Icc a b) : Lift (fun y => f (x,y)) c d (fun y => u (x,y)) :=
    ⟨by fun_prop,e x hx,n x hx⟩
  rw [index,(hor c (left_mem_Icc.mpr cd)).turn_eq ab,(hor d (right_mem_Icc.mpr cd)).turn_eq ab,
    (ver a (left_mem_Icc.mpr ab)).turn_eq cd,(ver b (right_mem_Icc.mpr ab)).turn_eq cd]
  grind

lemma index_split_x (hs : s ∈ Icc a b) (cd : c ≤ d) (hf : Continuous f)
    (hc : Clear f a b c d) :
    index f a b c d = index f a s c d + index f s b c d := by
  unfold index
  rw [turn_split hs.1 hs.2 (by fun_prop : Continuous fun x => f (x,c))
    (fun x hx => hc x c ⟨hx,left_mem_Icc.mpr cd,by simp⟩),
    turn_split hs.1 hs.2 (by fun_prop : Continuous fun x => f (x,d))
    (fun x hx => hc x d ⟨hx,right_mem_Icc.mpr cd,by simp⟩)]
  grind

lemma index_split_y (ab : a ≤ b) (ht : t ∈ Icc c d) (hf : Continuous f)
    (hc : Clear f a b c d) :
    index f a b c d = index f a b c t + index f a b t d := by
  unfold index
  rw [turn_split ht.1 ht.2 (by fun_prop : Continuous fun y => f (a,y))
    (fun y hy => hc a y ⟨left_mem_Icc.mpr ab,hy,by simp⟩),
    turn_split ht.1 ht.2 (by fun_prop : Continuous fun y => f (b,y))
    (fun y hy => hc b y ⟨right_mem_Icc.mpr ab,hy,by simp⟩)]
  grind

lemma turn_congr {u v : ℝ → ℂ} (h : EqOn u v (Icc a b)) : turn u a b = turn v a b := by
  have iff (w) : Lift u a b w ↔ Lift v a b w :=
    ⟨fun l => ⟨l.cont,fun x hx => (l.sq x hx).trans (h hx),l.nz⟩,
     fun l => ⟨l.cont,fun x hx => (l.sq x hx).trans (h hx).symm,l.nz⟩⟩
  have he : Lift u a b = Lift v a b := funext fun w => propext (iff w)
  unfold turn; rw [he]

lemma index_congr (ab : a ≤ b) (cd : c ≤ d)
    (h : ∀ x y, Rim a b c d x y → f (x,y) = g (x,y)) :
    index f a b c d = index g a b c d := by
  unfold index
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (turn_congr ?_) (turn_congr ?_))
      (congrArg₂ (· + ·) (turn_congr ?_) (turn_congr ?_))
  · exact fun x hx => h x c ⟨hx,left_mem_Icc.mpr cd,by simp⟩
  · exact fun x hx => h x d ⟨hx,right_mem_Icc.mpr cd,by simp⟩
  · exact fun y hy => h a y ⟨left_mem_Icc.mpr ab,hy,by simp⟩
  · exact fun y hy => h b y ⟨right_mem_Icc.mpr ab,hy,by simp⟩

lemma index_homotopy (ab : a ≤ b) (cd : c ≤ d)
    (H : ℝ → Point → ℂ) (hH : Continuous (Function.uncurry H))
    (hn : ∀ u ∈ Icc (0:ℝ) 1, ∀ x y, Rim a b c d x y → H u (x,y) ≠ 0) :
    index (H 0) a b c d = index (H 1) a b c d := by
  have hor (y) (hy : y ∈ Icc c d) (he : y = c ∨ y = d) :
      index (fun z => H z.2 (z.1,y)) a b 0 1 = 0 :=
    index_zero ab zero_le_one (hH.comp (show Continuous (fun z : Point => (z.2,z.1,y)) by fun_prop))
      (fun x hx u hu => hn u hu x y ⟨hx,hy,Or.inr (Or.inr he)⟩)
  have ver (x) (hx : x ∈ Icc a b) (he : x = a ∨ x = b) :
      index (fun z => H z.2 (x,z.1)) c d 0 1 = 0 :=
    index_zero cd zero_le_one (hH.comp (show Continuous (fun z : Point => (z.2,x,z.1)) by fun_prop))
      (fun y hy u hu => hn u hu x y ⟨hx,hy,he.imp_right Or.inl⟩)
  have h₁ := hor c (left_mem_Icc.mpr cd) (.inl rfl)
  have h₂ := hor d (right_mem_Icc.mpr cd) (.inr rfl)
  have h₃ := ver a (left_mem_Icc.mpr ab) (.inl rfl)
  have h₄ := ver b (right_mem_Icc.mpr ab) (.inr rfl)
  simp only [index] at h₁ h₂ h₃ h₄ ⊢
  grind

end
end Harborth.Transport
