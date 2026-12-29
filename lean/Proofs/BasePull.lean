import BaseReal

namespace Harborth.BasePaper.PL
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {l m n i j k : ℕ}

def pull (P : PL l m n) (f : V i j k → V l m n) (inj : Function.Injective f)
    (col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b) : PL i j k where
  pos := P.pos ∘ f
  inj := P.inj.comp inj
  pieces := fun a b => P.pieces (f a) (f b)
  rev := fun _ _ h => P.rev _ _ ((col _ _).mpr h)
  path := fun _ _ h => P.path _ _ ((col _ _).mpr h)
  simple := fun _ _ h => P.simple _ _ ((col _ _).mpr h)
  regular := fun _ _ _ _ h g a b c d => P.regular _ _ _ _ ((col _ _).mpr h)
    ((col _ _).mpr g) (inj.ne a) (inj.ne b) (inj.ne c) (inj.ne d)
  once := fun _ _ _ _ h g => P.once _ _ _ _ ((col _ _).mpr h) ((col _ _).mpr g)
  clean := fun _ _ _ h g => P.clean _ _ _ ((col _ _).mpr h) ((col _ _).mpr g)
  order := fun a b => P.order (f a) (f b)
  distinct := fun _ _ _ h g t => P.distinct _ _ _ ((col _ _).mpr h) ((col _ _).mpr g) (inj.ne t)
  spokes := fun _ _ _ h g t => P.spokes _ _ _ ((col _ _).mpr h) ((col _ _).mpr g) (inj.ne t)

/-- Each unoriented edge appears twice in the vertex sum. -/
theorem sumEdges (g : V l m n → V l m n → ℕ)
    (sym : ∀ a b, color a ≠ color b → g a b = g b a) :
    (∑ a, ∑ b, if color a ≠ color b then g a b else 0) =
      2 * ∑ e : Edge l m n, g (ends e).1 (ends e).2 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,ends,color,Finset.sum_add_distrib]
  simp [show (0:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 1 by decide]
  have ab (a : Fin l) (b : Fin m) := sym (.inr (.inl b)) (.inl a) (by simp [color])
  have bc (a : Fin m) (b : Fin n) := sym (.inr (.inr b)) (.inr (.inl a)) (by simp [color])
  have ca (a : Fin n) (b : Fin l) := sym (.inl b) (.inr (.inr a)) (by simp [color])
  simp_rw [ab,bc,ca]
  rw [Finset.sum_comm (γ := Fin m) (α := Fin l), Finset.sum_comm (γ := Fin n) (α := Fin m),
    Finset.sum_comm (γ := Fin l) (α := Fin n)]
  ring

def keeps (p : V l m n → Prop) (e : Edge l m n) := p (ends e).1 ∧ p (ends e).2

theorem sumPull (f : V i j k → V l m n) (inj : Function.Injective f)
    (col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b)
    (p : V l m n → Prop) (ran : ∀ x, x ∈ Set.range f ↔ p x)
    (g : V l m n → V l m n → ℕ) (sym : ∀ a b, color a ≠ color b → g a b = g b a) :
    (∑ e : Edge i j k, g (f (ends e).1) (f (ends e).2)) =
    ∑ e : Edge l m n, if keeps p e then g (ends e).1 (ends e).2 else 0 := by
  let h (a b) := if p a ∧ p b then g a b else 0
  have sh (a b) (w : color a ≠ color b) : h a b = h b a := by
    simp only [h,and_comm (a := p a),sym _ _ w]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← sumEdges (fun a b => g (f a) (f b)) (fun a b w => sym _ _ ((col a b).mpr w))]
  rw [show (∑ e : Edge l m n, if keeps p e then g (ends e).1 (ends e).2 else 0) = ∑ e : Edge l m n, h (ends e).1 (ends e).2 by apply Finset.sum_congr rfl; intro e _; by_cases h1 : p (ends e).1 ∧ p (ends e).2 <;> simp [keeps,h,h1]]
  rw [← sumEdges h sh]
  apply Fintype.sum_of_injective f inj
  · intro x hx
    simp [h,mt (ran x).mpr hx]
  intro x
  apply Fintype.sum_of_injective f inj
  · intro y hy
    simp [h,mt (ran y).mpr hy]
  intro y
  have pf (z) := (ran (f z)).mp (Set.mem_range_self z)
  simp only [h,pf,and_self,if_true,col]

def restricted (P : PL l m n) (p : V l m n → Prop) :=
  (∑ e, ∑ d, if keeps p e ∧ keeps p d then P.wt e d else 0) / 2

theorem pull_count (P : PL l m n) (f : V i j k → V l m n) (inj : Function.Injective f)
    (col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b)
    (p : V l m n → Prop) (ran : ∀ x, x ∈ Set.range f ↔ p x) :
    (P.pull f inj col).cr = P.restricted p := by
  let g (a b : V l m n) := ∑ d : Edge i j k, number (P.pieces a b)
    (P.pieces (f (ends d).1) (f (ends d).2))
  have s (a b) (w : color a ≠ color b) : g a b = g b a := by
    simp only [g,P.rev a b w,reverseLeft]
  change (∑ e : Edge i j k, g (f (ends e).1) (f (ends e).2)) / 2 = _
  unfold restricted
  rw [sumPull f inj col p ran g s]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases t : keeps p e
  · simp only [t,true_and,if_true]
    exact sumPull f inj col p ran (fun a b => number (P.pathOf e) (P.pieces a b))
      (fun a b w => by rw [P.rev a b w,reverseRight])
  simp [t]

theorem reindex (P : PL l m n) (f : V i j k → V l m n) (inj : Function.Injective f)
    (col : ∀ a b, color (f a) ≠ color (f b) ↔ color a ≠ color b)
    (surj : Function.Surjective f) : Good i j k P.cr := by
  refine ⟨P.pull f inj col, ?_⟩
  rw [P.pull_count f inj col (fun _ => True) (fun x => iff_true_intro (surj x))]
  simp [restricted,keeps,cr]

def ex : V m l n → V l m n
  | .inl x => .inr (.inl x)
  | .inr (.inl y) => .inl y
  | .inr (.inr z) => .inr (.inr z)

def rx : V n m l → V l m n
  | .inl x => .inr (.inr x)
  | .inr (.inl y) => .inr (.inl y)
  | .inr (.inr z) => .inl z

theorem swap (P : PL l m n) : Good m l n P.cr := by
  have h : Function.LeftInverse ex (@ex l m n) := by rintro (a|b|c) <;> rfl
  have r : Function.RightInverse ex (@ex l m n) := by rintro (a|b|c) <;> rfl
  exact P.reindex ex h.injective (by rintro (a|b|c) (x|y|z) <;> simp [ex,color]) r.surjective

theorem revParts (P : PL l m n) : Good n m l P.cr := by
  have h : Function.LeftInverse rx (@rx l m n) := by rintro (a|b|c) <;> rfl
  have r : Function.RightInverse rx (@rx l m n) := by rintro (a|b|c) <;> rfl
  exact P.reindex rx h.injective (by rintro (a|b|c) (x|y|z) <;> simp [rx,color]) r.surjective

#print axioms swap
#print axioms revParts
end
end Harborth.BasePaper.PL
