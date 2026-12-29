import ConvexSection
import EvenStageDetector

/-! Card 142, Lemma 2a (injectivity) and Theorem 3. -/
namespace Harborth.SplitAll
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.BasePaper.Spoke
open Harborth.BasePaper.Spoke.Convex Finset
noncomputable section
variable {K : Type} [Field K] {m n a b d c : ℕ}

theorem small_width (size : a+b+3=n) (small : min (a+1) (b+1) ≤ 2)
    (φ : GenField n (ZMod 2) →+* K) (L : Tournament (Fin n)) (f : BivPoly K a b)
    (h : ∀ p ≤ b, ∀ q ≤ a, response L (φ ∘ genNodes n (ZMod 2)) (evalBiv f) p q = 0) :
    f = 0 :=
  small_row_zero size (by omega) φ L f (row_zero_of_response L _ _ h)

variable (T : Tournament (Rim m n))

def edge (i : Fin m) (p : Fin n) (j : Fin m) (q : Fin n) :=
  (T.adj (.inl i) (.inl j) + T.adj (.inr p) (.inl j)) +
    (T.adj (.inl i) (.inr q) + T.adj (.inr p) (.inr q))

def boundary (K : Type) [Field K] : Pairing K m n :=
  fun i p j q => tourEntry (edge T i p j q)

variable [CharP K 2]

lemma edge_adj (i j : Fin m) (p q : Fin n) :
    edge T i p j q + edge T j q i p =
      (if i = j then 1 else 0) + (if p = q then 1 else 0) := by
  have f (x y : Rim m n) : T.adj x y + T.adj y x = if x = y then 0 else 1 := by
    by_cases e : x = y
    · simp [e,T.irrefl]
    exact (T.complete _ _ e).trans (if_neg e).symm
  calc
    _ = (T.adj (.inl i) (.inl j) + T.adj (.inl j) (.inl i)) +
        (T.adj (.inr p) (.inr q) + T.adj (.inr q) (.inr p)) +
        (T.adj (.inr p) (.inl j) + T.adj (.inl j) (.inr p)) +
        (T.adj (.inl i) (.inr q) + T.adj (.inr q) (.inl i)) := by unfold edge; ring
    _ = _ := by simp only [f,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte]
                split_ifs <;> decide

lemma adj : Adjacency (boundary T K) := by
  intro i p j q
  rw [CharTwo.sub_eq_add,boundary,boundary,← tourEntry_add,edge_adj,tourEntry_add]
  split_ifs <;> simp

lemma kill (A B : EdgeVec K m n) (h : cyclic B) :
    bil (boundary T K) A B = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun p _ => ?_
  simp only [boundary,edge,tourEntry_add,add_mul,sum_add_distrib,← mul_sum,h.1,mul_zero,
    zero_add]
  rw [sum_comm,sum_comm (f:=fun j q => tourEntry (K:=K) (T.adj (.inr p) (.inr q)) * B j q)]
  simp [← mul_sum,h.2]

def rowTour (i : Fin m) : Tournament (Fin n) where
  adj p q := if p=q then 0 else edge T i p i q
  irrefl := by simp
  complete p q ne := by simp [ne,Ne.symm ne,edge_adj]

lemma row_match (i : Fin m) (p q : Fin n) (ne : p ≠ q) :
    Seven.entry K (rowTour T i) p q = boundary T K i p i q := by
  simp [Seven.entry,rowTour,ne,boundary]

theorem boundary_zero [Infinite K] (T : Tournament (Rim (2*a+1) (2*d)))
    (hd : 0 < d) (hc : c ≤ 2*d) (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (hu : Function.Injective u) (ht : Function.Injective t) (ind : SixColumn.Independent t)
    (J : Extract.Box K c n) (cap : Caps a d J) (sy : Extract.Symm J)
    (off : OffRow u t (boundary T K) J) : J = 0 := by
  refine descent u t (boundary T K) hu ?_ J cap sy off
  intro n J cap sy off i f g
  obtain ⟨bounds,width⟩ := section_caps cap (u i)
  have z : sectionTri d J (u i) = 0 := by
    apply triangular (rowTour T i) hd ht ind (section_symm sy _) bounds width
    intro p q hp hq hpq
    rw [response_eq]
    simp_rw [← section_value hc]
    rw [← diag_cut u t _ J hu ht (adj T) (kill T) cap off i p q hpq (by omega) (by omega)]
    simp only [SixColumn.evenResponse,SixColumn.response,SixColumn.MM,SixColumn.M,mul_sum,sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · simp [e,CharTwo.add_self_eq_zero]
    rw [row_match T i x y e]
  have e := congrFun (congrFun z (Fin.castLE hc f)) (Fin.castLE hc g)
  simpa [sectionTri] using e

#print axioms small_width
#print axioms boundary_zero
end
end Harborth.SplitAll
