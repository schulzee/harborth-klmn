import TripCutEmbed

namespace Harborth.TripArc.Cut
open Harborth.Upper Harborth.MainConjecture
open scoped Classical
noncomputable section

variable {l m n a b c : ℕ}

def ab : Cut l m n l m where
  v := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  inj := by rintro (i|j) (k|r) h <;> simp_all
  edge := Sum.inl
  ends_eq := fun _ => .inl rfl

def bc : Cut l m n m n where
  v := Sum.inr
  inj := Sum.inr_injective
  edge := Sum.inr ∘ Sum.inl
  ends_eq := fun _ => .inl rfl

def ca : Cut l m n n l where
  v := Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl
  inj := by rintro (i|j) (k|r) h <;> simp_all
  edge := Sum.inr ∘ Sum.inr
  ends_eq := fun _ => .inl rfl

def flip (C : Cut l m n a b) : Cut l m n b a where
  v := C.v ∘ Sum.swap
  inj := C.inj.comp (Equiv.sumComm _ _).injective
  edge := C.edge ∘ Prod.swap
  ends_eq := fun e => (C.ends_eq e.swap).symm

def merge (L : Cut l m n a b) (R : Cut l m n a c)
    (same : ∀ i, R.v (.inl i) = L.v (.inl i))
    (dis : ∀ j k, L.v (.inr j) ≠ R.v (.inr k)) : Cut l m n a (b+c) where
  v := Sum.elim (fun i => L.v (.inl i))
    ((Sum.elim (fun j => L.v (.inr j)) (fun k => R.v (.inr k))) ∘ finSumFinEquiv.symm)
  inj := by
    have aux : Function.Injective (Sum.elim (fun i => L.v (.inl i))
        (Sum.elim (fun j => L.v (.inr j)) (fun k => R.v (.inr k)))) := by
      rintro (i|j|k) (i'|j'|k') h <;>
        simp only [Sum.elim_inl,Sum.elim_inr] at h
      · exact congrArg _ (Sum.inl.inj (L.inj h))
      · cases L.inj h
      · rw [← same] at h; cases R.inj h
      · cases L.inj h
      · exact congrArg Sum.inr (congrArg Sum.inl (Sum.inr.inj (L.inj h)))
      · exact False.elim (dis _ _ h)
      · rw [← same] at h; cases R.inj h
      · exact False.elim (dis _ _ h.symm)
      · exact congrArg Sum.inr (congrArg Sum.inr (Sum.inr.inj (R.inj h)))
    intro x y h
    apply (Equiv.sumCongr (Equiv.refl (Fin a)) (finSumFinEquiv (m := b) (n := c)).symm).injective
    apply aux
    cases x <;> cases y <;> exact h
  edge := fun e => Sum.elim (fun j => L.edge (e.1,j)) (fun k => R.edge (e.1,k))
    (finSumFinEquiv.symm e.2)
  ends_eq := by
    rintro ⟨i,j⟩
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
    cases finSumFinEquiv.symm j with
    | inl x => exact L.ends_eq (i,x)
    | inr y => rw [← same]; exact R.ends_eq (i,y)

def cutA : Cut l m n l (m+n) := merge ab ca.flip (fun _ => rfl) (by intros; simp [ab,ca,flip])
def cutB : Cut l m n m (n+l) := merge bc ab.flip (fun _ => rfl) (by intros; simp [ab,bc,flip])
def cutC : Cut l m n n (l+m) := merge ca bc.flip (fun _ => rfl) (by intros; simp [ca,bc,flip])

theorem sumMerge (L : Cut l m n a b) (R : Cut l m n a c) (same dis)
    (g : Edge l m n → ℕ) :
    (∑ e, g ((merge L R same dis).edge e)) = (∑ e, g (L.edge e)) + ∑ d, g (R.edge d) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (finSumFinEquiv (m := b) (n := c)),Fintype.sum_sum_type]
  simp only [merge, Equiv.symm_apply_apply, Sum.elim_inl,Sum.elim_inr]

theorem sumFlip (C : Cut l m n a b) (g : Edge l m n → ℕ) :
    (∑ e, g (C.flip.edge e)) = ∑ e, g (C.edge e) :=
  Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

theorem sumA (g : Edge l m n → ℕ) :
    (∑ e, g (cutA.edge e)) = (∑ e, g (ab.edge e)) + ∑ e, g (ca.edge e) := by
  exact (sumMerge ab ca.flip (fun _ => rfl) (by intros; simp [ab,ca,flip]) g).trans
    (congrArg (_ + ·) (sumFlip ca g))

theorem sumB (g : Edge l m n → ℕ) :
    (∑ e, g (cutB.edge e)) = (∑ e, g (bc.edge e)) + ∑ e, g (ab.edge e) := by
  exact (sumMerge bc ab.flip (fun _ => rfl) (by intros; simp [bc,ab,flip]) g).trans
    (congrArg (_ + ·) (sumFlip ab g))

theorem sumC (g : Edge l m n → ℕ) :
    (∑ e, g (cutC.edge e)) = (∑ e, g (ca.edge e)) + ∑ e, g (bc.edge e) := by
  exact (sumMerge ca bc.flip (fun _ => rfl) (by intros; simp [ca,bc,flip]) g).trans
    (congrArg (_ + ·) (sumFlip bc g))

theorem sumAll (g : Edge l m n → ℕ) :
    (∑ e, g e) = (∑ e, g (ab.edge e)) + ((∑ e, g (bc.edge e)) + ∑ e, g (ca.edge e)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

end
end Harborth.TripArc.Cut
