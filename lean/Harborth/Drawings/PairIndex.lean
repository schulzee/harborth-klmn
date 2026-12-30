import Harborth.Drawings.CrossingIndex

/-!
# The index of two independent edges of a drawing
The index of the parameter square does not depend on the order of the edges (`index_symm`). If it
is not zero, the edges have a common point (`meet_of_index`). If the edges cross at each common
point, it is the parity of the number of these points (`parity`). Paper: Lemma `lem:table`.
-/

namespace Harborth.Transport
noncomputable section
open Set

variable {l m n : ℕ}

lemma extend_val (f : unitInterval → Point) (x : unitInterval) : extend f x = f x := by
  simp [extend,projIcc_of_mem _ x.property]

lemma extend_inj {f : unitInterval → Point} (h : Function.Injective f) :
    InjOn (extend f) (Icc 0 1) := by
  intro x hx y hy e
  rw [extend,extend,projIcc_of_mem _ hx,projIcc_of_mem _ hy] at e
  exact congrArg Subtype.val (h e)

/-- Exchange the two arcs: transpose the rectangle and negate the function. -/
lemma index_swap {a b c d : ℝ} {f : Point → ℂ} (ab : a ≤ b) (cd : c ≤ d) (hf : Continuous f)
    (hc : Clear f a b c d) :
    index (fun p => -f (p.2,p.1)) c d a b = index f a b c d := by
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have h₁ := left_mem_Icc.mpr cd
  have h₂ := right_mem_Icc.mpr cd
  have e₁ := turn_neg cd (by fun_prop : Continuous fun y => f (a,y))
    (fun y hy => hc a y ⟨ha,hy,by simp⟩)
  have e₂ := turn_neg cd (by fun_prop : Continuous fun y => f (b,y))
    (fun y hy => hc b y ⟨hb,hy,by simp⟩)
  have e₃ := turn_neg ab (by fun_prop : Continuous fun x => f (x,c))
    (fun x hx => hc x c ⟨hx,h₁,by simp⟩)
  have e₄ := turn_neg ab (by fun_prop : Continuous fun x => f (x,d))
    (fun x hx => hc x d ⟨hx,h₂,by simp⟩)
  unfold index
  simp only [e₁,e₂,e₃,e₄]
  generalize turn (fun y => f (a,y)) c d = t₁
  generalize turn (fun y => f (b,y)) c d = t₂
  generalize turn (fun x => f (x,c)) a b = t₃
  generalize turn (fun x => f (x,d)) a b = t₄
  generalize twist (f (a,c)) = w₁
  generalize twist (f (a,d)) = w₂
  generalize twist (f (b,c)) = w₃
  generalize twist (f (b,d)) = w₄
  revert t₁ t₂ t₃ t₄ w₁ w₂ w₃ w₄
  decide

end
end Harborth.Transport

namespace Harborth.Drawing
noncomputable section
open Set Transport
variable {l m n : ℕ} (D : Drawing l m n) {e d : Edge l m n}

abbrev path (e : Edge l m n) := extend (D.arc e)
@[fun_prop] lemma path_cont (e) : Continuous (D.path e) :=
  (D.cont e).comp continuous_projIcc

@[simp] lemma path_start (e) : D.path e 0 = D.pos (ends e).1 :=
  (extend_val (D.arc e) 0).trans (D.start e)
@[simp] lemma path_finish (e) : D.path e 1 = D.pos (ends e).2 :=
  (extend_val (D.arc e) 1).trans (D.finish e)

lemma path_mem (e) (x) : D.path e x ∈ range (D.arc e) := ⟨_,rfl⟩

lemma not_vertex (h : Independent e d) {z : Point} (he : z ∈ range (D.arc e))
    (hd : z ∈ range (D.arc d)) : z ∉ range D.pos := by
  rintro ⟨v,rfl⟩
  by_cases a : v = (ends e).1
  · subst v; exact D.noVertex d _ h.1 h.2.1 hd
  by_cases b : v = (ends e).2
  · subst v; exact D.noVertex d _ h.2.2.1 h.2.2.2 hd
  exact D.noVertex e v a b he

lemma independent_ne (h : Independent e d) : e ≠ d :=
  fun he => h.1 (congrArg (fun i => (ends i).1) he)

lemma path_avoid {v : Vertex l m n} (a : v ≠ (ends e).1) (b : v ≠ (ends e).2) (x : ℝ) :
    coord (D.path e x) - coord (D.pos v) ≠ 0 := by
  intro h
  exact D.noVertex e v a b ⟨_,coord.injective (sub_eq_zero.mp h)⟩

lemma clear (h : Independent e d) : Clear (diff (D.path e) (D.path d)) 0 1 0 1 := by
  rintro x y ⟨_,_,hr⟩ hz
  have eq := diff_zero.mp hz
  have nv := D.not_vertex h (D.path_mem e x) (eq.symm ▸ D.path_mem d y)
  apply nv
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨_,(D.path_start e).symm⟩
  · exact ⟨_,(D.path_finish e).symm⟩
  · exact ⟨_,(eq.trans (D.path_start d)).symm⟩
  · exact ⟨_,(eq.trans (D.path_finish d)).symm⟩

/-- The index does not depend on the order of the two edges. -/
theorem index_symm (h : Independent e d) :
    index (diff (D.path d) (D.path e)) 0 1 0 1 = index (diff (D.path e) (D.path d)) 0 1 0 1 := by
  rw [← index_swap zero_le_one zero_le_one (continuous_diff (D.path_cont e) (D.path_cont d))
    (D.clear h)]
  congr 1
  funext p
  simp [diff]

/-- A common point of two independent edges, if the index is not zero. -/
theorem meet_of_index (h : Independent e d)
    (hi : index (diff (D.path e) (D.path d)) 0 1 0 1 ≠ 0) : (D.meetings e d).Nonempty := by
  by_contra hn
  apply hi
  apply index_zero zero_le_one zero_le_one (continuous_diff (D.path_cont e) (D.path_cont d))
  intro x hx y hy hz
  have eq := diff_zero.mp hz
  have he : D.path e x ∈ range (D.arc e) := D.path_mem e x
  have hd : D.path e x ∈ range (D.arc d) := eq ▸ D.path_mem d y
  exact hn ⟨_,⟨he,hd⟩,D.not_vertex h he hd⟩

/-- If the edges cross at each common point, the index is the parity of their number. -/
theorem parity (ht : D.Transverse) (h : Independent e d) :
    index (diff (D.path e) (D.path d)) 0 1 0 1 = ((D.meetings e d).ncard : Bit) := by
  let S := zeros (diff (D.path e) (D.path d)) 0 1 0 1
  let point : Point → Point := fun p => D.path e p.1
  have eq (p : Point) (hp : p ∈ S) : D.path e p.1 = D.path d p.2 := diff_zero.mp hp.2.2
  have inj : InjOn Prod.fst S := by
    intro p hp q hq he
    exact Prod.ext he (extend_inj (D.simple d) hp.2.1 hq.2.1
      ((eq p hp).symm.trans ((congrArg (D.path e) he).trans (eq q hq))))
  have ip : InjOn point S := fun _ hp _ hq he =>
    inj hp hq (extend_inj (D.simple e) hp.1 hq.1 he)
  have image : point '' S = D.meetings e d := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      have he : point p ∈ range (D.arc e) := D.path_mem e p.1
      have hd : point p ∈ range (D.arc d) := ⟨_,(eq p hp).symm⟩
      exact ⟨⟨he,hd⟩,D.not_vertex h he hd⟩
    · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,_⟩
      have ex := (extend_val (D.arc e) x).trans hx
      have ey := (extend_val (D.arc d) y).trans hy
      exact ⟨(x,y),⟨x.property,y.property,diff_zero.mpr (ex.trans ey.symm)⟩,ex⟩
  have fin : (point '' S).Finite := image.symm ▸
    (D.finite e d (independent_ne h)).subset sdiff_subset
  have hi (p : Point) (hp : p ∈ S) : LocalIndex (diff (D.path e) (D.path d)) p.1 p.2 1 := by
    let x : unitInterval := ⟨p.1,hp.1⟩
    let y : unitInterval := ⟨p.2,hp.2.1⟩
    have a : D.arc e x = D.arc d y :=
      (extend_val _ x).symm.trans ((eq _ hp).trans (extend_val _ y))
    exact CrossAt.localIndex (ht e d (independent_ne h) x y a
      (D.not_vertex h ⟨x,rfl⟩ ⟨y,a.symm⟩))
  rw [← image,ip.ncard_image]
  exact index_count zero_le_one zero_le_one (continuous_diff (D.path_cont e) (D.path_cont d))
    (D.clear h) (fin.of_finite_image ip) inj hi

end
end Harborth.Drawing
