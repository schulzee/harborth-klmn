import Harborth.SmallSizes.EqualLifts
import Harborth.SmallSizes.LiftCorrections
import Harborth.Count.Pairs.Paired
import Harborth.OneGrid.SecondSpace.GridFinal
import Harborth.SmallSizes.NarrowTransfer

/-!
# Small sizes: the first inequality on an odd grid with half-sizes at least one
Paper: Theorem `thm:first` for an odd grid, Section `sec:small`.
-/

namespace Harborth.OddGrid.Slot
open Lim
variable {a b n : ℕ}

theorem pricePos (ha : 1 ≤ a) (hb : 1 ≤ b) (B : B1 a b n) (v : Fin n) :
    price B v ≤ excess B := by
  rw [← price_hub v B]
  let G := hub v B
  obtain ⟨F⟩ := posFamiliesPos G ha hb (buildAPos G ha (divideAPos ha hb))
    (buildBPos G hb (divideBPos ha hb))
  obtain ⟨A,C,z⟩ := level_zero G
  obtain ⟨W,⟨w⟩⟩ := tagged F z (fun s t => gen_liftPos z ha hb s t)
  have k := admissible_boundPos ha hb G W w.sys w.lift w.present w.mixed
  change price G 0 ≤ excess G
  rw [excess,le_sub_iff_add_le,add_comm]
  exact w.size.trans (Int.ofNat_le.mpr k)

end Harborth.OddGrid.Slot

namespace Harborth.OddPairs
open Finset Harborth.OddGrid Harborth.OddGrid.Slot
open Harborth.OddGrid.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Module

theorem family_boundPos (ha : 1 ≤ a) (hb : 1 ≤ b)
    (F : Families G) : cost G 0 ≤ excess G := by
  obtain ⟨f,li,mem⟩ := stages F (by omega) (by omega) (min a b) le_rfl
  let W := Submodule.span (K a b) (Set.range f)
  have inc : W ≤ allGen G := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem i).1)
  have rep (x : W) : ∃ S T, GenA G S ∧ GenB G T ∧ x.val = S.r 0 + rev (T.r 0) :=
    inc x.property
  choose S T h k r using rep
  have cap := admissible_boundPos ha hb G W (fun i => ⟨S i,T i⟩)
    (fun i => (gen_lift (h i) (k i)).1) r (fun i j => (gen_lift (h i) (k j)).2)
  unfold W at cap
  rw [finrank_span_eq_card li,Fintype.card_fin] at cap
  have e := Int.ofNat_le.mpr cap
  push_cast at e
  unfold cost excess
  rw [le_sub_iff_add_le,add_comm]
  simp_rw [add_comm (sigmaA G 0 _ : ℤ)]
  exact e

end
end Harborth.OddPairs

namespace Harborth.OddPairs.Paired
open Harborth.OddGrid Harborth.OddGrid.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.OddGrid.Slot.Lim (y_ne x_ne)

lemma injectDualPos (ha : 1 ≤ a) (hb : 1 ≤ b) (j : ℕ) :
    Function.Injective (dual a b (a+(j+1)) (b+(j+1)) 0).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext z
  rcases z with ⟨q,r⟩|⟨p,r⟩
  · exact congrFun (distinguish_any (n:=b+(j+1)) (by omega) (by omega)
      (show 3 ≤ a+b+1 by omega) (Sum.inr : O b → T a b) Sum.inr_injective
      (fun i => f (.inl (i,r))) (by
        intro m n
        have h := congrFun hf (.inl (r,m,n))
        simpa [dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,
          zeroB,y,Fintype.sum_prod_type,ite_mul] using h)) q
  · exact congrFun (distinguish_any (n:=a+(j+1)) (by omega) (by omega)
      (show 3 ≤ a+b+1 by omega) (Sum.inl : O a → T a b) Sum.inl_injective
      (fun i => f (.inr (i,r))) (by
        intro m n
        have h := congrFun hf (.inr (m,r,n))
        simpa [dual,mulVecLin_apply,fromBlocks_mulVec,mulVec,dotProduct,
          zeroA,x,Fintype.sum_prod_type,ite_mul] using h)) p

end
end Harborth.OddPairs.Paired

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed Module
noncomputable section
variable {a b n : ℕ}

def PairBoundPos : Prop := ∀ {a b n : ℕ}, 1 ≤ a → 1 ≤ b → ∀ (G : B1 a b n) (v : Fin n)
    (j : ℕ), j < min a b → s G j ≤ (sigmaA G v (j+1) : ℤ) + sigmaB G v (j+1)

end
end Harborth.OddPairs

namespace Harborth.OddPairs
open Harborth.OddGrid Module LinearMap Paired

theorem pairBoundPos : PairBoundPos := by
  intro a b n ha hb G v j hj
  have d := specialize_full G v (a-j) (b-j) (a+(j+1)) (b+(j+1))
  unfold full at d
  rw [multiplier_kernel,multiplier_kernel,ker_eq_bot.mpr (injectDualPos ha hb j),finrank_bot,
    add_zero] at d
  have h : finrank (K a b) (sys G v j 1) ≤ finrank (K a b) (sys G v j 0) :=
    (Nat.le_add_right _ _).trans d
  refine (lower G v hj).trans ?_
  exact_mod_cast h.trans (limit G v j)

end Harborth.OddPairs
