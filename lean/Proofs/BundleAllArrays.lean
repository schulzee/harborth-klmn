import BundleAllWide

/-! Arbitrary coefficient arrays at the end of the row finish, #129 §5.1. -/
namespace Harborth.EvenStage.BundleAll
open Harborth.PoleCoefficients OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ} {J : Array4 K m n}

lemma pairs_of_alt (F : Alt4 J) (M : Submodule K (Func K))
    (ok : ∀ i j k l, J i j k l ≠ 0 →
      mono i.val k.val j.val l.val + mono j.val l.val i.val k.val ∈ M) :
    value J ∈ M := by
  let b (i j : I m) (k l : I n) :=
    if i < j ∨ (i=j ∧ k<l) then J i j k l else 0
  have e (i j k l) : b i j k l + b j i l k = J i j k l := by
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,h.ne',h.not_gt]
    · subst j
      rcases lt_trichotomy k l with g|g|g
      · simp [b,g,g.not_gt]
      · subst l; simp [b,F.2]
      · simpa [b,g,g.not_gt] using F.1 i i l k
    · simpa [b,h,h.ne,h.ne',h.not_gt] using F.1 j i l k
  have repr : value J = ∑ i, ∑ j, ∑ k, ∑ l, b i j k l •
      (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) := by
    funext u s v y
    simp only [value,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => ∑ k, ∑ l, b i j k l * mono j.val l.val i.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun k l => b j i k l * mono i.val l.val j.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← e i j k l]
    unfold mono; ring
  rw [repr]
  refine M.sum_mem fun i _ => M.sum_mem fun j _ => M.sum_mem fun k _ => M.sum_mem fun l _ => ?_
  by_cases z : J i j k l = 0
  · simp [b,z]
  exact M.smul_mem _ (ok i j k l z)


def EndCaps (a d L : ℕ) (J : Array4 K m n) :=
  ∀ i j k l, J i j k l ≠ 0 → Allowed a d L 0 i.val k.val j.val l.val ∧
    (d+2 ≤ i.val → i.val+k.val+1 ≤ a+d)

lemma split_array (hd : 2 ≤ d) (alt : Alt4 J) (cap : EndCaps a d L J) :
    ∃ P, Wide.Dec a d L (value J) P := by
  apply pairs_of_alt alt (Wide.splitSpace a d L)
  intro i j k l z
  exact Submodule.add_mem _ (Wide.split_mono hd (cap _ _ _ _ z))
    (Wide.split_mono hd (cap j i l k (by rwa [alt.1 j i l k])))

lemma series_zero [Infinite K] {f : Fin m → K} (z : ∀ u, series f u = 0) : ∀ i, f i = 0 := by
  let x : Fin (m+1) ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  exact interpolate (A:=m) x.injective f (by intro i hi; omega) univ (by simp) (fun i _ => z _)

lemma value_zero [Infinite K] (z : value J = 0) : J = 0 := by
  have e (u v s y : K) : series (fun i => grid (slice J i v) s y) u = 0 :=
    (expand J _ _ _ _).symm.trans (congrFun (congrFun (congrFun (congrFun z u) s) v) y)
  have g (i v s y) : grid (slice J i v) s y = 0 := series_zero (fun u => e u v s y) i
  have q (i v k y) : series (slice J i v k) y = 0 :=
    series_zero (f:=fun b => series (slice J i v b) y) (fun s => g i v s y) k
  have w (i k l v) : series (fun j => J i j k l) v = 0 := series_zero (q i v k) l
  funext i j k l
  exact series_zero (w i k l) j

#print axioms split_array
#print axioms value_zero
end
end Harborth.EvenStage.BundleAll
