import EightColumn

/-! Repeated column division with the enlarged support, at order two. -/
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ} {D : Data K (2*m+1) 8} {J : Arr K m}

def LowRow (J : Arr K m) : Prop := ∀ i j k l, J i j k l ≠ 0 → k.val ≤ m

lemma Fits.low_alt (F : Fits D J) (low : LowRow J) :
    eval J ∈ Alternating m 4 2 0 := by
  apply F.pairs
  intro i j k l ne
  have c := F.cap i j k l ne
  have hk := low i j k l ne
  have hl := low j i l k (by rwa [F.alt.1 j i l k])
  apply Submodule.subset_span
  refine ⟨_,_,_,_,?_,rfl⟩
  unfold Allowed PoleCoefficients.Fits
  unfold Cap at c
  unfold OrderOne.Shift.I at i j
  omega

lemma Fits.low_box (F : Fits D J) (low : LowRow J) :
    eval J ∈ PoleCoefficients.Box m 5 := by
  apply F.pairs
  intro i j k l ne
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨_,_,_,_,Nat.le_of_lt_succ i.isLt,low i j k l ne,rfl⟩
  · exact Submodule.subset_span ⟨_,_,_,_,Nat.le_of_lt_succ j.isLt,
      low j i l k (by rwa [F.alt.1 j i l k]),rfl⟩

lemma arr_zero (D : Data K (2*m+1) 8) (hm : 2 ≤ m) (z : eval J = 0) : J = 0 := by
  let emb (i : Fin 6) (k : Fin (m+2)) : PoleCoefficients.Index m 4 :=
    (⟨i.val,by omega⟩,⟨k.val,by omega⟩)
  have repr : eval J = ∑ i, ∑ j, ∑ k, ∑ l, J i j k l •
      (PoleCoefficients.mon (emb i k) (emb j l) : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,PoleCoefficients.mon,mono,emb]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  funext i j k l
  have e := congrArg (probe (d:=4) D (emb i k) (emb j l)) (repr.symm.trans z)
  simp only [map_sum,map_smul,probe_mon,map_zero,smul_eq_mul,emb,Prod.mk.injEq,Fin.mk.injEq,
    ← Fin.ext_iff] at e
  simpa [ite_and,mul_ite,sum_ite_irrel] using e

variable [CharP K 2]

lemma Fits.low_tests (F : Fits D J) (low : LowRow J)
    {P : Pairing K (2*m+1) 8} (hp : Path P) (hl : D.lift = lift D.matrix P) :
    Tests (d:=4) D (eval J) m := by
  intro p q k l hpd hq hk he
  induction p generalizing q with
  | zero => exact raw_small D hp hl (F.low_box low) (by omega) (by omega)
  | succ p ih =>
    by_cases hc : p+1+5+2 ≤ 8
    · exact raw_small D hp hl (F.low_box low) hc (by omega)
    have hz := shift D (eval J) p q k l
    rw [F.tiers (4-(p+1)) (by omega) p q k l (by omega) (by omega)
      (by omega) (by omega), ih (q+1) (by omega) (by omega), sub_zero] at hz
    exact hz

theorem Fits.low_zero (D : Data K (2*m+1) 8) (r : Fin (2*m+1)) (t : Fin 8)
    (hm : 2 ≤ m) (φ : GenField (2*m+1) (ZMod 2) →+* K)
    (hx : D.x = φ ∘ genNodes (2*m+1) (ZMod 2)) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) {J : Arr K m}
    (F : Fits (D.along (root r t)) J) (low : ∀ i j k l, J i j k l ≠ 0 → k.val ≤ m) :
    J = 0 := by
  let G := D.along (root r t)
  have axes : Axes (d:=4) G := by
    intro p q k l
    obtain ⟨A,B⟩ := ind.axes k l p q
    exact ⟨B,A⟩
  have xi : Tri.Independent G.x := by
    intro i
    obtain ⟨δ,e,_⟩ := ind (fun j => if i=j then 1 else 0) 0
    exact ⟨δ,e⟩
  apply arr_zero D hm
  exact translated_zero (d:=4) G (columnTour (d:=4) G adj) (by omega) (by omega) φ hx
    axes xi (order_column (d:=4) G adj) ho adj (path_root r t) rfl (D.root_binary r t)
    (F.low_alt low) F.cross F.tiers (F.low_tests low (path_root r t) rfl)

#print axioms Fits.low_zero
end
end Harborth.EvenStage.Eight
