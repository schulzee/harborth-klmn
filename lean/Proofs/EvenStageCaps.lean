import EvenStageTranslation

/-! Reduction of the two consecutive slice bounds to equations (2),(3)
of card 202. A slice records the terms after clearing denominators.
The other power in the same axis can only decrease on expansion. -/
namespace Harborth.EvenStage
open Polynomial
noncomputable section
variable {K : Type} [Field K] {a d L f e g h : ℕ}

def SliceHit (K : Type) [Field K] (i : ℕ) (source : ℕ → Prop) : Prop :=
  ∃ (m N : ℕ) (c : Fin m → K[X]) (b : Fin m → ℕ),
    (∀ r, c r ≠ 0 → source (b r)) ∧ (shiftSlice c b).natDegree ≤ N ∧
    ((shiftSlice c b).coeff N).coeff i ≠ 0

lemma SliceHit.extract {i t : ℕ} {source : ℕ → Prop} (hit : SliceHit K i source)
    (lo : ∀ k, source k → t ≤ k) : ∃ k, source k ∧ i+t ≤ k := by
  obtain ⟨_,_,c,b,hb,deg,h⟩ := hit
  obtain ⟨r,hr,high⟩ := leading_source c b (fun r ne => lo _ (hb r ne)) deg h
  exact ⟨_,hb r hr,high⟩

def RowHit (K : Type) [Field K] (a d L f e g h : ℕ) :=
  SliceHit K e fun k => ∃ l ≥ h, orig a d L ((f:ℤ)-d+1) ((k:ℤ)-a+1)
    ((g:ℤ)-d+1) ((l:ℤ)-a+1)

def ColumnHit (K : Type) [Field K] (a d L f e g h : ℕ) :=
  SliceHit K f fun p => ∃ q ≥ g, RowHit K a d L p e q h

lemma row_bound (hit : RowHit K a d L f e g h) :
    let F := (f:ℤ)-d+1
    let y := (e:ℤ)-a+1
    let G := (g:ℤ)-d+1
    let H := (h:ℤ)-a+1
    caps L F (y+max 0 F) G H ∧ y ≤ f := by
  obtain ⟨k,⟨l,hl,cap⟩,high⟩ := SliceHit.extract (t:=f+1-d) hit (by
    rintro k ⟨l,_,h⟩
    unfold orig at h
    omega)
  unfold orig caps at cap
  dsimp [caps]
  omega

lemma column_bound (hit : ColumnHit K a d L f e g h) :
    let F := (f:ℤ)-d+1
    let y := (e:ℤ)-a+1
    let G := (g:ℤ)-d+1
    let H := (h:ℤ)-a+1
    caps L F y G H ∧ translated L F y G H := by
  obtain ⟨p,⟨q,hq,r⟩,high⟩ := SliceHit.extract (t:=e+1-a) hit (by
    rintro p ⟨q,_,hr⟩
    have b := row_bound hr
    dsimp at b
    omega)
  have b := row_bound r
  dsimp [caps] at b
  dsimp [caps,translated]
  omega

theorem translated_caps (hit : ColumnHit K a d L f e g h)
    (rev : ColumnHit K a d L g h f e) :
    rowFirst L ((f:ℤ)-d+1) ((e:ℤ)-a+1) ((g:ℤ)-d+1) ((h:ℤ)-a+1) :=
  ⟨(column_bound hit).1,(column_bound hit).2,(column_bound rev).2⟩

theorem translated_caps_reverse (hit : ColumnHit K d a L e f h g)
    (rev : ColumnHit K d a L h g e f) :
    colFirst L ((f:ℤ)-d+1) ((e:ℤ)-a+1) ((g:ℤ)-d+1) ((h:ℤ)-a+1) :=
  translated_caps hit rev

theorem first_strip {a d e g h : ℕ}
    (cap : colFirst 1 1 ((e:ℤ)-a+1) ((g:ℤ)-d+1) ((h:ℤ)-a+1)) :
    e+2 ≤ a ∧ h+3 ≤ a ∧ g+2 ≤ d := by
  dsimp [colFirst,rowFirst,caps,translated] at cap
  omega

#print axioms translated_caps
#print axioms translated_caps_reverse
#print axioms first_strip
end
end Harborth.EvenStage

