import TwoOdd47Pairs

/-! R98 Lemma 4.2. Equal outer widths in the mixed crossing count. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed
open Finset Polynomial Module Harborth.EvenStage.Positive.Filtration
open Harborth.BasePaper.Pencil (starC)
open Harborth.Even47 (F weight)
open Harborth.TwoEven47 (constant_dim mix)
noncomputable section
variable {a h d : ℕ} {Z : Type} [Field Z] (φ : K a h →+* Z)
variable (u : Fin (2*d) → Z)
abbrev srcA := space u (fun _ => rowsA φ 0) d
abbrev srcB := space u (fun _ => rowsB φ 0) d

theorem sources (hu : Function.Injective u) :
    tau a h (2*d) ≤
      (finrank Z (srcA φ u):ℤ) + finrank Z (srcB φ u) := by
  rw [srcA,srcB,constant_dim hu (by omega),constant_dim hu (by omega)]
  have p := Nat.mul_le_mul_left d (rowsA_dim φ)
  have q := Nat.mul_le_mul_left d (rowsB_dim φ)
  zify at p q
  have half (x : ℕ) : (2*x+1)*(2*d)/2 = (2*x+1)*d := by
    rw [← mul_assoc,mul_right_comm];omega
  rw [tau,half,half]
  push_cast
  linarith only [p,q]

variable [CharP Z 2] (B : B1 a h (2*d)) (u : Fin (2*d) → Z)
variable (f : srcA φ u) (g : srcB φ u)

theorem form_zero (hu : Function.Injective u) (b : Fin (2*d)) :
    ∑ c, weight u c * ∑ p, ∑ q, ∑ r,
      term φ B c (ev (u c) f.val) p q r * value φ (ev (u c) g.val) p q r = 0 := by
  have hf := (mem_space.mp f.property).1
  have hg := (mem_space.mp g.property).1
  have hg' : g.val ∈ box Z _ (2*d-d) := by rw [show 2*d-d=d by omega];exact hg
  refine Eq.trans ?_ (rect_zero hu ((test B b (a+1) h a (h+1)).map φ) hf hg')
  refine sum_congr rfl fun c _ => ?_
  rw [← form_eval,hub_test B b c (a+1) h a (h+1) (by omega) (by omega)]

theorem sample_ortho (hu : Function.Injective u) (b : Fin (2*d)) :
    ∑ z : ↥(marks B), Mixed.scale φ u z.val * samples φ B u f.val z * samples φ B u g.val z = 0 := by
  have eq := form_zero φ B u f g hu b
  let v (z : Places a h (2*d)) := Mixed.scale φ u z *
    value φ (ev (u z.1) f.val) z.2.1 z.2.2.1 z.2.2.2 *
    value φ (ev (u z.1) g.val) z.2.1 z.2.2.1 z.2.2.2
  suffices H : ∑ z ∈ marks B, v z = 0 by
    rw [← sum_attach] at H
    exact H
  rw [marks,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ eq
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => ?_
  simp only [v,Mixed.scale,Mixed.term,mask]
  by_cases e : r = .inl p
  · subst r
    simp [vanA φ ((mem_space.mp f.property).2 c) p q]
  by_cases z : r = .inr q
  · subst r
    simp [vanB φ ((mem_space.mp g.property).2 c) p q]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide)
      (B.bit (.inl (p,q)) (starC c r)) with k|k
  · simp [k]
  simp only [e,z,k,ne_eq,not_false_eq_true,true_and,if_true,map_one,mul_one]
  ring


def both (φ : K a h →+* Z) (B : B1 a h (2*d)) (u : Fin (2*d) → Z) (j i : ℕ) :=
  D u (localA φ B j) i + D u (localB φ B j) i

theorem initial (hu : Function.Injective u) (b : Fin (2*d)) :
    tau a h (2*d) ≤ mix B (ix a h) + both φ B u 0 d := by
  apply (sources φ u hu).trans
  have h := rank_pair (fun z : ↥(marks B) => Mixed.scale φ u z.val) (fun z => scale_ne φ u hu z.val)
    ((samples φ B u).domRestrict (srcA φ u))
    ((samples φ B u).domRestrict (srcB φ u))
    (fun f g => sample_ortho φ B u f g hu b)
  have e := (Nat.cast_le (α:=ℤ)).mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Fintype.card_coe,marks_card] at e
  exact e.trans (add_le_add le_rfl (add_le_add
    (kernels φ B u (rowsA φ 0) d).le (kernels φ B u (rowsB φ 0) d).le))


#print axioms initial
end
end Harborth.TwoOdd47
