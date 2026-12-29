import ThreeOdd47Mask
namespace Harborth.ThreeOdd47.Slot
open Finset Harborth.Upper
open Harborth.ThreeOdd47.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def diagK : Kernel a b := fun p q => if p = q then 1 else 0
def active : Kernel a b := fun p q => if (p,q) ∈ crossings G then 1 else 0

theorem symm_bit (p q : Grid a b) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2) :
    G.bit (.inl p) (.inl q) = G.bit (.inl q) (.inl p) :=
  G.disjoint _ _ (by simp [Separate,ends,hp,hq])

theorem split_rect : rect G = active G + (fun p q => active G q p) + col G + row G + diagK := by
  funext p q
  by_cases hp : p.1 = q.1
  · by_cases hq : p.2 = q.2
    · obtain rfl := Prod.ext hp hq
      simp [rect,active,col,row,diagK,crossings,entry,G.diag]
    simp [active,col,row,diagK,crossings,hp,hq,ne_of_apply_ne Prod.snd hq]
  by_cases hq : p.2 = q.2
  · simp [active,col,row,diagK,crossings,hp,hq,ne_of_apply_ne Prod.fst hp]
  have eq := symm_bit G p q hp hq
  rcases lt_or_gt_of_ne hp with h|h <;>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (G.bit (.inl p) (.inl q)) with c|c <;>
    simp [active,col,row,diagK,crossings,hp,hq,ne_of_apply_ne Prod.fst hp,h,h.not_gt,
      Ne.symm hq,rect,entry,← eq,c]

theorem active_fold (f : Poly a b) :
    fold (active G) f =
      ∑ z : ↥(crossings G), wt z.val.1 * wt z.val.2 * atPair z.val.1 z.val.2 f := by
  rw [fold_apply,← Fintype.sum_prod_type' (fun p q => wt p * wt q * active G p q * atPair p q f)]
  rw [← Finset.sum_subtype (crossings G) (fun _ => Iff.rfl) (fun z => wt z.1 * wt z.2 * atPair z.1 z.2 f)]
  simp [active,mul_ite,ite_mul]

theorem split_R (f : Poly a b) :
    R G f = fold (active G) f + fold (active G) (rev f) +
      fold (col G) f + fold (row G) f + fold diagK f := by
  unfold R
  rw [split_rect]
  simp only [fold_add,fold_rev]

#print axioms split_R
#print axioms active_fold
end
end Harborth.ThreeOdd47.Slot
