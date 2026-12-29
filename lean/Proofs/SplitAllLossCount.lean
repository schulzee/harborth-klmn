import SplitAllLoss
namespace Harborth.SplitAll.Loss
open Harborth.Paper1 Harborth.EvenStage Harborth.BasePaper.Spoke Harborth.BasePaper.Spoke.Convex Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}
set_option maxHeartbeats 2200000

lemma pair_unique {v : Fin n → K} (hv : Function.Injective v) (h : SixColumn.Independent v)
    (i j k l : Fin n) (ij : i ≠ j) (eq : v i + v j = v k + v l) :
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  by_cases ik : i = k
  · exact Or.inl ⟨ik,hv (add_left_cancel (by rw [← ik] at eq;exact eq))⟩
  by_cases il : i = l
  · exact Or.inr ⟨il,hv (add_left_cancel (by rw [← il,add_comm (v k)] at eq;exact eq))⟩
  obtain ⟨D,e⟩ := h (fun p => if p = i then 1 else 0)
  have z := congrArg D eq
  simp [map_add,e,ij.symm,Ne.symm ik,Ne.symm il] at z

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K) (w : Rim (2*a+1) (2*d) → ℕ)
lemma no_swap (hw : Function.Injective w) (i j : Fin (2*a+1)) (x y : Fin (2*d))
    (ij : i ≠ j) (xy : x ≠ y) (h : alt w i j x y) : ¬ alt w i j y x := by
  have h₁ := hw.ne (show (.inl i : Rim (2*a+1) (2*d)) ≠ .inl j by simp [ij])
  have h₂ := hw.ne (show (.inr x : Rim (2*a+1) (2*d)) ≠ .inr y by simp [xy])
  have ne (i : Fin (2*a+1)) (x : Fin (2*d)) :=
    hw.ne (show (.inl i : Rim (2*a+1) (2*d)) ≠ .inr x by simp)
  have := ne i x
  have := ne i y
  have := ne j x
  have := ne j y
  unfold Convex.alt arc at *
  omega

def rs (e : Index a d) := u e.1 + u e.2.2.1
def cs (e : Index a d) := t e.2.1 + t e.2.2.2

lemma unique (hu : Function.Injective u) (ht : Function.Injective t) (hw : Function.Injective w)
    (iu : SixColumn.Independent u) (it : SixColumn.Independent t)
    {e z : Index a d} (a₁ : Cross w e) (a₂ : Cross w z)
    (r : rs u e = rs u z) (s : cs t e = cs t z) : z = e ∨ z = rev e := by
  rcases e with ⟨i,x,j,y⟩
  rcases z with ⟨k,b,l,c⟩
  simp only [Cross,rs,cs] at *
  rcases pair_unique hu iu i j k l a₁.1 r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases pair_unique ht it x y b c a₁.2.1 s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact (no_swap w hw _ _ _ _ a₁.1 a₁.2.1 a₁.2.2 a₂.2.2).elim
  · exact (no_swap w hw _ _ _ _ a₁.1 a₁.2.1 a₁.2.2
      ((alt_flip w hw _ _ _ _ a₂.1 a₂.2.1).mp a₂.2.2)).elim
  · exact Or.inr rfl

theorem few (hu : Function.Injective u) (ht : Function.Injective t) (hw : Function.Injective w)
    (iu : SixColumn.Independent u) (it : SixColumn.Independent t)
    {lost : Index a d → Prop} (S : Finset (K × K))
    (small : S.card ≤ min (a+d-1) (min (2*a+1) (2*d-1)))
    (hit : ∀ e, Cross w e → lost e → (rs u e,cs t e) ∈ S) : Covered u t w lost := by
  classical
  intro e h l
  let T := S.erase (rs u e,cs t e)
  have size : T.card + 1 = S.card := card_erase_add_one (hit _ h l)
  let A := T.filter fun z => z.1 ≠ rs u e
  let B := T.filter fun z => ¬z.1 ≠ rs u e
  have ct : A.card + B.card = T.card := card_filter_add_card_filter_not _
  have := card_image_le (s:=A) (f:=Prod.fst)
  have := card_image_le (s:=B) (f:=Prod.snd)
  refine ⟨A.image Prod.fst,B.image Prod.snd,by omega,by omega,by omega,?_,?_,?_⟩
  · rintro x
    obtain ⟨z,hz,eq⟩ := mem_image.mp x
    exact (mem_filter.mp hz).2 eq
  · rintro x
    obtain ⟨z,hz,eq⟩ := mem_image.mp x
    obtain ⟨m,r⟩ := mem_filter.mp hz
    exact (mem_erase.mp m).1 (Prod.ext (not_not.mp r) eq)
  intro z ne nr hz lz
  have mem : (rs u z,cs t z) ∈ T := by
    refine mem_erase.mpr ⟨fun eq => ?_,hit _ hz lz⟩
    exact (unique u t w hu ht hw iu it h hz (congrArg Prod.fst eq.symm)
      (congrArg Prod.snd eq.symm)).elim ne nr
  by_cases r : rs u z ≠ rs u e
  · exact Or.inl (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨mem,r⟩))
  exact Or.inr (mem_image_of_mem Prod.snd (mem_filter.mpr ⟨mem,r⟩))

#print axioms few
end
end Harborth.SplitAll.Loss
