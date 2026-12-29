import ThreeOdd47Iso

namespace Harborth.ThreeOdd47.Slot
open Finset Harborth.Upper MvPolynomial
open Harborth.Even47 (weight)
open Harborth.ThreeOdd47.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

theorem complement : col G + (fun p q => col G q p) = deltaY + diagK := by
  funext p q
  by_cases hy : p.2 = q.2
  · by_cases hx : p.1 = q.1
    · obtain rfl := Prod.ext hx hy
      simp [deltaY,col,diagK,CharTwo.add_self_eq_zero]
    have z := G.adj (.inl p) (.inl q) (by simp [ne_of_apply_ne Prod.fst hx])
      (by simp [Separate,ends,hy])
    simp only [Pi.add_apply,deltaY,col,diagK,hy,hx,Ne.symm hx,ne_eq,not_false_eq_true,
      and_self,if_true,ne_of_apply_ne Prod.fst hx,if_false,add_zero,rect,entry,← map_add,z,map_one]
  simp [deltaY,col,diagK,hy,Ne.symm hy,ne_of_apply_ne Prod.snd hy]

theorem complement_col {f : Poly a b}
    (h : f ∈ span a b (fun x _ s _ => x+s < 4*a)) :
    fold (col G) (f + rev f) = fold diagK f := by
  have z : fold deltaY f = 0 := by
    apply fold_span h
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  rw [map_add,← fold_rev,← fold_add,complement,fold_add,z,zero_add]

theorem fold_diag (f : Poly a b) :
    fold diagK f = ∑ p : O a, ∑ q : O b, (weight x p * weight y q)^2 * atPair (p,q) (p,q) f := by
  simp [fold_apply,diagK,mul_ite,ite_mul,Fintype.sum_prod_type,wt,pow_two]

theorem col_same {f g : Poly a b} (h : ∀ p q r, atPair (p,q) (r,q) f = atPair (p,q) (r,q) g) :
    fold (col G) f = fold (col G) g := by
  rw [fold_apply,fold_apply]
  refine sum_congr rfl fun ⟨p,q⟩ _ => sum_congr rfl fun ⟨r,s⟩ _ => ?_
  by_cases e : q = s
  · subst s; rw [h]
  simp [col,e]

#print axioms complement_col
#print axioms fold_diag
end
end Harborth.ThreeOdd47.Slot
