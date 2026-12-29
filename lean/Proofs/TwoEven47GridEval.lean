import TwoEven47GridDiagonal
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap Harborth.Paper1
set_option maxHeartbeats 500000

def atPair (J : Slot a d) (z : Pair a d) := J z.1.2 z.1.1 z.2.2 z.2.1

def ordered (D : B1 a d) : Slot a d →ₗ[K a d] Values D where
  toFun J := (fun z => atPair J z.val,fun z => atPair J z.val.swap)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem ordered_pair (D : B1 a d) (J L : Slot a d) :
    pairing D (ordered D J) (ordered D L) = R D (wz a d * J * rev L) := by
  have t : pairing D (ordered D J) (ordered D L) =
      onBoth D (fun z => atPair J z * atPair L z.swap) := by
    rw [both,← sum_attach]
    simp [pairing]
    rfl
  rw [t]
  change onBoth D _ = slotSum D _
  simp only [onBoth,Fintype.sum_prod_type,scale,atPair,Prod.swap_prod_mk,
    slotSum,entry,Pi.mul_apply,wz,rev]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem vanishes (e : ordered D J = 0) : Vanish D J := by
  intro i p q r h g bit
  rcases lt_or_gt_of_ne h with u|u
  · let z : ↥(crossings D) := ⟨((p,i),(r,q)),mem_filter.mpr ⟨mem_univ _,u,g,bit⟩⟩
    exact congrFun (congrArg Prod.fst e) z
  · have w := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [ends,Ne.symm h,Ne.symm g])
    let z : ↥(crossings D) := ⟨((r,q),(p,i)),mem_filter.mpr ⟨mem_univ _,u,g.symm,w.symm.trans bit⟩⟩
    exact congrFun (congrArg Prod.snd e) z

theorem zero_pair (h : J ∈ spanOf (support a d)) (g : L ∈ spanOf (support a d))
    (t : target D (wz a d * J * rev L) = 0) (u : target D (wz a d * L * rev J) = 0) :
    pairing D (ordered D J) (ordered D L) = 0 := by
  rw [ordered_pair,mask D h g,t,add_zero]
  have e : wz a d * J * rev L = rev (wz a d * L * rev J) := by
    funext i p q r
    simp only [wz,rev,Pi.mul_apply]; ring
  rw [e]
  exact u

#print axioms vanishes
#print axioms zero_pair
end
end Harborth.TwoEven47.Grid
