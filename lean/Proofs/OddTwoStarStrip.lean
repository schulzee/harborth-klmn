import OddTwoStarRep
import OddTwoStarKey
import OddTwoStarReduce
import OddTwoStarBox

/-! The strip tests in the translated three-tier system. The extra test
powers fill the two detector rectangles exactly. -/
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.EvenScalar Harborth.EvenScalar.Grid Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
    (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d)) (J : Arr K a d)
    (fit : Fits (D.along (root r c)) J) (ha : 3 ≤ a) (hd : 3 ≤ d)
include fit ha hd

lemma top_strip {S : Finset (Fin (2*d))} (g : D.FreeGauge S) (hc : c ∈ S)
    (small : S.card ≤ d) (ord : Ordered (fun p q => D.matrix p c q c)) :
    ∀ j ∈ S, ∀ s y, top J s (D.u j) y = 0 := by
  intro j hj
  suffices (fun s y => top J s (D.u j) y) = 0 from
    fun s y => congrFun (congrFun this s) y
  apply detect D.hx ord (L:=a+1) (b:=a-3) (by omega) (rep_col fit (Fin.last (d+1)) (by simp) (D.u j))
  intro k l hk hl
  refine isolate D.hu small (fun j => localTest D.x (fun p q => D.matrix p c q c)
    (fun s y => top J s (D.u j) y) k l) ?_ j hj
  intro t ht
  rw [← U_reduce D c g hc ha (top J)
    (fun v y => ((top_box fit).first v y).mono (by omega))
    (fun s v => ((top_box fit).last s v).mono (by omega)) k t l (by omega) hl]
  exact top_key D r c J fit ha hd k t l (by omega) (by omega) (by omega)

lemma col_strip {S : Finset (Fin (2*d))} (g : D.FreeGauge S) (hc : c ∈ S)
    (small : S.card ≤ d) (ord : Ordered (fun p q => D.matrix p c q c)) :
    ∀ j ∈ S, ∀ s y, mid J s (D.u j) y = 0 := by
  intro j hj
  let P := fun s v y => mid J s v y + (v + ∑ i, D.u i)*top J s v y
  have eq : (fun s y => P s (D.u j) y) = (fun s y => mid J s (D.u j) y) := by
    funext s y; simp [P,top_strip D r c J fit ha hd g hc small ord j hj]
  have f (v y) : Deg (a+1) (fun s => P s v y) :=
    (((mid_box fit).first v y).mono (by omega)).add
      ((Deg.konst (a:=0) _).mul ((top_box fit).first v y) (by omega))
  have h (s v) : Deg (a-3) (P s v) :=
    ((mid_box fit).last s v).add
      ((Deg.konst (a:=0) _).mul ((top_box fit).last s v) (by omega))
  suffices (fun s y => mid J s (D.u j) y) = 0 from
    fun s y => congrFun (congrFun this s) y
  apply detect D.hx ord (L:=a+1) (b:=a-3) (by omega) (rep_col fit ⟨d,by omega⟩ le_rfl (D.u j))
  intro k l hk hl
  change localTest _ _ (fun s y => mid J s (D.u j) y) _ _ = _
  rw [← eq]
  refine isolate D.hu small (fun j => localTest D.x (fun p q => D.matrix p c q c)
    (fun s y => P s (D.u j) y) k l) ?_ j hj
  intro t ht
  rw [← U_reduce D c g hc ha P f h k t l (by omega) hl]
  exact mid_key D r c J fit ha hd k t l (by omega) (by omega) hl

lemma row_strip {S : Finset (Fin (2*a+1))} (g : D.transpose.FreeGauge S) (hr : r ∈ S)
    (small : S.card ≤ a+1) (ord : Ordered (fun i j => D.matrix r i r j)) :
    ∀ q ∈ S, ∀ u v, row J u v (D.x q) = 0 := by
  intro q hq
  by_cases d3 : d = 3
  · simp [row_small fit d3]
  have d4 : 4 ≤ d := by omega
  suffices (fun u v => row J u v (D.x q)) = 0 from
    fun u v => congrFun (congrFun this u) v
  apply detect D.hu ord (L:=d+1) (b:=d-4) (by omega) (rep_row fit (D.x q))
  intro p t hp ht
  refine isolate D.hx small (fun q => localTest D.u (fun i j => D.matrix r i r j)
    (fun u v => row J u v (D.x q)) p t) ?_ q hq
  intro l hl
  rw [← V_reduce D r c g hr d4 (row J)
    (fun v y => ((row_box fit).first v y).mono (by omega))
    (fun u y => (row_box fit).middle u y) p t l (by omega) (by omega)]
  exact row_key D r c J fit ha hd p t l (by omega) (by omega) (by omega)

#print axioms top_strip
#print axioms col_strip
#print axioms row_strip
end
end Harborth.EvenStage.OddTwo.Star
