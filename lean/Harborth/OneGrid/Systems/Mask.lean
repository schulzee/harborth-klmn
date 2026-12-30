import Harborth.OneGrid.Systems.Systems
import Harborth.Count.Odd.Division

/-!
# One grid: systems of lift type: Mask
Paper: Sections `sec:lifts` and `sec:systems`.
Parts: MaskKernel, MaskFree, Mask, MaskSplit, MaskPair. Last result: `R_pair`.
-/

/-! ### MaskKernel -/
section
namespace Harborth.OddGrid.Slot
open Finset Harborth.Chains.Pencil Harborth.Upper
open Harborth.OddGrid.Mixed (entry tri_cycle pair_cycle tri)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
def z (p : Grid a b) : Fin 2 → T a b := ![.inl p.1,.inr p.2]
def atom (i j : Fin 2) : Kernel a b := fun p q =>
  entry G (starC 0 (OddGrid.Slot.z p i)) (starC 0 (OddGrid.Slot.z q j))
def deltaX : Kernel a b := fun p q => if p.1 = q.1 then 1 else 0
def deltaY : Kernel a b := fun p q => if p.2 = q.2 then 1 else 0

theorem spoke_rev (p : Grid a b) (r : T a b) :
    entry G (starC 0 r) (.inl p) =
      entry G (.inl p) (starC 0 r) + if r = .inl p.1 ∨ r = .inr p.2 then 1 else 0 := by
  have eq : Independent (.inl p) (starC (0 : Fin 1) r) ↔ ¬ (r = .inl p.1 ∨ r = .inr p.2) := by
    rw [Mixed.sep,not_or]
  unfold entry
  split
  next h =>
    have g := G.adj (.inl p) (starC 0 r) (by cases r <;> simp [starC]) (mt eq.mp (not_not.mpr h))
    rw [← CharTwo.add_eq_zero,← map_one (algebraMap Common.F (K a b)),add_comm _ (_+_),
      add_right_comm,← map_add,g,CharTwo.add_self_eq_zero]
  next h => rw [G.disjoint _ _ (eq.mpr h),add_zero]

theorem expand : rect G = spoke G + (fun p q => spoke G q p) + deltaX + deltaY +
    atom G 0 0 + atom G 0 1 + atom G 1 0 + atom G 1 1 := by
  funext p q
  have u := pair_cycle G (tri_cycle 0 p.1 p.2) (tri_cycle 0 q.1 q.2)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,tri,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero,spoke_rev] at u
  rw [← CharTwo.add_eq_zero]
  simp only [rect,Pi.add_apply,spoke,deltaX,deltaY,atom,OddGrid.Slot.z,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_or,or_false] at u
  exact Eq.trans (by ac_rfl) u

end
end Harborth.OddGrid.Slot
end

/-! ### MaskFree -/
section
namespace Harborth.OddGrid.Slot
open Finset
open Harborth.Common (weight)
open Harborth.OddGrid.Mixed (low_power)
noncomputable section
variable {a b : ℕ} (C : Kernel a b)

theorem fold_add (D : Kernel a b) (f : Poly a b) :
    fold (C+D) f = fold C f + fold D f := by
  simp only [fold_apply,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem fold_rev (f : Poly a b) :
    fold (fun p q => C q p) f = fold C (rev f) := by
  rw [fold_apply,fold_apply,sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [rev_at,mul_comm (wt q)]

theorem fold_flip (i j k l : ℕ) :
    fold (fun p q => C q p) (mono k l i j) = fold C (mono i j k l) := by
  rw [fold_apply,fold_apply,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [at_mono,at_mono]
  ring

variable {i j k l : ℕ}
theorem freeX (hi : i < 2*a) (e : ∀ p p' q r, C (p,q) r = C (p',q) r) :
    fold C (mono i j k l) = 0 := by
  rw [fold_apply,sum_comm]
  apply sum_eq_zero
  intro r _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro q _
  have h := low_power (xin (a:=a) (h:=b)) (m:=i) (by simp [O]; omega)
  rw [← zero_mul (weight (y (a:=a)) q * y (a:=a) q ^ j * wt r * C (r.1,q) r * x r.1^k * y r.2^l),
    ← h,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [e p r.1,at_mono]
  simp only [wt]
  ring

theorem freeY (hj : j < 2*b) (e : ∀ p q q' r, C (p,q) r = C (p,q') r) :
    fold C (mono i j k l) = 0 := by
  rw [fold_apply,sum_comm]
  apply sum_eq_zero
  intro r _
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro p _
  have h := low_power (yin (a:=a) (h:=b)) (m:=j) (by simp [O]; omega)
  rw [← zero_mul (weight (x (h:=b)) p * x (h:=b) p ^ i * wt r * C (p,r.2) r * x r.1^k * y r.2^l),
    ← h,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [e p q r.2,at_mono]
  simp only [wt]
  ring

theorem freeS (hk : k < 2*a) (e : ∀ p p' q r, C r (p,q) = C r (p',q)) :
    fold C (mono i j k l) = 0 := by
  rw [← fold_flip]
  exact freeX _ hk e

theorem freeT (hl : l < 2*b) (e : ∀ p q q' r, C r (p,q) = C r (p,q')) :
    fold C (mono i j k l) = 0 := by
  rw [← fold_flip]
  exact freeY _ hl e

end
end Harborth.OddGrid.Slot
end

/-! ### Mask -/
section
namespace Harborth.OddGrid.Slot
open Finset MvPolynomial Harborth.Chains.Pencil
open Harborth.OddGrid.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem fold_span {C : Kernel a b} {P : Pred} (hf : f ∈ span a b P)
    (h : ∀ i j k l, P i j k l → fold C (mono i j k l) = 0) : fold C f = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ hf
  rintro _ ⟨i,j,k,l,he,rfl⟩
  exact h i j k l he

theorem free_target (hf : f ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b)) : M G f = 0 := by
  apply fold_span hf
  intro i j k l h
  let A : Kernel a b := fun p q => entry G (.inl p) (starC 0 (.inl q.1))
  let B : Kernel a b := fun p q => entry G (.inl p) (starC 0 (.inr q.2))
  rw [show spoke G = A+B from rfl,fold_add,freeT A h.2 (by intros; rfl),
    freeS B h.1 (by intros; rfl),add_zero]

theorem delta_zero (hx : xi ∣ f) : fold deltaX f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [atPair,xi,h,CharTwo.add_self_eq_zero]
  simp [deltaX,h]

theorem mask_rule (hf : f ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b)) (hx : xi ∣ f) :
    R G f = M G f + M G (rev f) := by
  unfold four at hf
  have h0 : fold deltaY f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  have h1 : fold (atom G 0 0) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : j < 2*b
    · exact freeY _ hi (by intros; rfl)
    exact freeT _ (by omega) (by intros; rfl)
  have h2 : fold (atom G 0 1) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : j < 2*b
    · exact freeY _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  have h3 : fold (atom G 1 0) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeT _ (by omega) (by intros; rfl)
  have h4 : fold (atom G 1 1) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  unfold R M
  rw [expand]
  simp only [fold_add,fold_rev,delta_zero hx,h0,h1,h2,h3,h4,add_zero]

end
end Harborth.OddGrid.Slot
end

/-! ### MaskSplit -/
section
namespace Harborth.OddGrid.Slot
open Finset Harborth.Upper
open Harborth.OddGrid.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

def diagK : Kernel a b := fun p q => if p = q then 1 else 0
def active : Kernel a b := fun p q => if (p,q) ∈ crossings G then 1 else 0

theorem symm_bit (p q : Grid a b) (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2) :
    G.bit (.inl p) (.inl q) = G.bit (.inl q) (.inl p) :=
  G.disjoint _ _ (by simp [Independent,ends,hp,hq])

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

end
end Harborth.OddGrid.Slot
end

/-! ### MaskPair -/
section
namespace Harborth.OddGrid.Slot
open Finset MvPolynomial
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem at_mul (p q : Grid a b) (f g : Poly a b) :
    atPair p q (f*g) = atPair p q f * atPair p q g := by simp [atPair]

theorem diag_zero (hx : xi ∣ f) : fold diagK f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p = q
  · subst q
    simp [atPair,xi,CharTwo.add_self_eq_zero]
  simp [diagK,h]

theorem row_zero (hx : xi ∣ f) : fold (row G) f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [atPair,xi,h,CharTwo.add_self_eq_zero]
  simp [row,h]

theorem col_zero (hy : eta ∣ f) : fold (col G) f = 0 := by
  obtain ⟨g,rfl⟩ := hy
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.2 = q.2
  · simp [atPair,eta,h,CharTwo.add_self_eq_zero]
  simp [col,h]

theorem ordered_mul (hf : ordered G f = 0) (g : Poly a b) : ordered G (f*g) = 0 := by
  apply Prod.ext
  · funext z
    have h : atPair z.val.1 z.val.2 f = 0 := congrFun (congrArg Prod.fst hf) z
    exact (at_mul _ _ _ _).trans (by rw [h,zero_mul]; rfl)
  · funext z
    have h : atPair z.val.2 z.val.1 f = 0 := congrFun (congrArg Prod.snd hf) z
    exact (at_mul _ _ _ _).trans (by rw [h,zero_mul]; rfl)

theorem active_zero (hf : ordered G f = 0) : fold (active G) f = 0 := by
  rw [active_fold]
  refine sum_eq_zero fun z _ => ?_
  rw [show atPair z.val.1 z.val.2 f = 0 from congrFun (congrArg Prod.fst hf) z,mul_zero]

theorem R_col (hf : ordered G f = 0) (hx : xi ∣ f) : R G f = fold (col G) f := by
  rw [split_R,active_zero G hf,active_zero G (ordered_rev G _ hf),row_zero G hx,diag_zero hx]
  simp

theorem R_pair (f g : Poly a b) :
    R G (wz*f*rev g) = pairing G (ordered G f) (ordered G g) := by
  have hx : xi ∣ (wz*f*rev g) := ⟨eta*f*rev g,by unfold wz xi eta; ring⟩
  have hy : eta ∣ (wz*f*rev g) := ⟨xi*f*rev g,by unfold wz xi eta; ring⟩
  rw [split_R,row_zero G hx,diag_zero hx,col_zero G hy,add_zero,add_zero,add_zero,
    active_fold,active_fold,← sum_add_distrib]
  change _ = ∑ z : ↥(crossings G), scale z.val *
    (atPair z.val.1 z.val.2 f * atPair z.val.2 z.val.1 g +
     atPair z.val.2 z.val.1 f * atPair z.val.1 z.val.2 g)
  refine sum_congr rfl fun z _ => ?_
  simp only [rev_at,at_mul]
  simp [wt,scale,atPair,wz]
  ring

end
end Harborth.OddGrid.Slot
end
