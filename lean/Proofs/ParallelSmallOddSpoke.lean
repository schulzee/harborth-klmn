import ParallelSmallOddOrder
import ParallelSmallOddRibbon

/-! The spoke test on the ribbon of a good drawing. The additional mixed
conditions are only needed for the outermost coefficient at order one. -/
namespace Harborth.ParallelSmallOdd.Grid
open Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n d b h : ℕ}
    (P : TripArc.Stars l m n) (G : Grid K l m)

def diag (b : ℕ) : Submodule K (Box K (b+1)) where
  carrier := {f | ∀ u, ev _ (G.w u) (G.w u) f = 0}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} a b u => by rw [map_add,a u,b u,add_zero]
  smul_mem' := fun c x a u => by rw [map_smul,a u,smul_zero]

lemma separated (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    (i : Fin n) (f : Box K (b+1)) (z : f ∈ G.diag b)
    (eq : pair (G.S i) (G.U d) P b f =
      pair (G.U d) (G.S i) P b f + pair (G.U d) (G.U d) P b f) : f = 0 := by
  have q := G.balance P hd hm hl i i f
  rw [← eq,add_assoc] at q
  have e : ∀ x : Box K b, x + x = 0 := by
    intro x; funext i j; exact CharTwo.add_self_eq_zero _
  rw [e,add_zero] at q
  obtain ⟨o,ord⟩ := orientation (K:=K) P i (b:=b) (by omega)
  refine detect_order (w:=G.w) G.distinct f ?_
    (fun u v => P.matrix K (starC i u) (starC i v)) o ord ?_
  · intro u
    exact z u
  intro a c
  have qq := congrFun (congrFun q a) c
  rw [pair_apply] at qq
  refine Eq.trans ?_ qq
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change _ = ((den G.w u)⁻¹ * G.w u ^ a.val) * ((den G.w v)⁻¹ * G.w v ^ c.val) *
    ev _ (G.w u) (G.w v) f * P.matrix K (starC i u) (starC i v)
  ring

variable (D : TripArc.Stars l m (2*h+1))
theorem spoke_test (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (M : Fin (2*h+1) → Fin (2*h+1) → Box K (b+1))
    (zero : ∀ i j u v, u = v ∨ D.matrix K (starC i u) (starC j v) ≠ 0 →
      ev _ (G.w u) (G.w v) (M i j) = 0)
    (total : ∀ r s, r+s < 2*h → moment x M r s = 0)
    (left : ∀ i s, s < h → ∀ u v, D.matrix K (starC i u) (.inl v) ≠ 0 →
      vec _ ((G.S i).val u) ((G.U (n:=2*h+1) d).val v) (∑ j, wt x s j • M i j) = 0)
    (right : ∀ j r, r < h → ∀ v u, D.matrix K (.inl v) (starC j u) ≠ 0 →
      vec _ ((G.U (n:=2*h+1) d).val v) ((G.S j).val u) (∑ i, wt x r i • M i j) = 0) :
    ∀ i j, M i j = 0 := by
  apply joint hx (G.diag b) (fun i => pair (G.S i) (G.U d) D b)
    (fun j => pair (G.U d) (G.S j) D b) (pair (G.U d) (G.U d) D b)
    (G.separated D hd hm hl) M _ _ total
  · intro i s hs
    rw [← show pair (G.S i) (G.U d) D b (∑ j, wt x s j • M i j) =
        ∑ j, wt x s j • pair (G.S i) (G.U d) D b (M i j) by simp]
    exact pair_zero _ _ _ _ (left i s hs)
  · intro j r hr
    rw [← show pair (G.U d) (G.S j) D b (∑ i, wt x r i • M i j) =
        ∑ i, wt x r i • pair (G.U d) (G.S j) D b (M i j) by simp]
    exact pair_zero _ _ _ _ (right j r hr)
  · intro i j
    exact fun u => zero i j u u (.inl rfl)
  · intro i j
    have t := G.balance D hd hm hl i j (M i j)
    rw [pair_zero (G.S i) (G.S j) D (M i j) (fun u v e => zero i j u v (.inr e)),zero_add] at t
    funext a c
    have v := congrFun (congrFun t a) c
    simp only [Pi.add_apply,Pi.zero_apply] at v
    exact sub_eq_zero.mp ((CharTwo.sub_eq_add _ _).trans v)

#print axioms spoke_test
end
end Harborth.ParallelSmallOdd.Grid
