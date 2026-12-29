import RibbonCount
import KTwoLower
import KTwoGrid
import KTwoEnum
import KTwoContract
import RibbonGeometry
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
namespace Harborth.Two.GridModel
open Harborth.Ribbon Harborth.Upper Harborth.Two.Support
open scoped Classical
noncomputable section
abbrev F := RatFunc (ZMod 2)
instance infiniteF : Infinite F := Infinite.of_injective
    (algebraMap (Polynomial (ZMod 2)) F) (IsFractionRing.injective _ _)

variable {m n : ℕ}
def nodes (i : Row m) : F := Infinite.natEmbedding F i.val
theorem node_inj : Function.Injective (@nodes m) :=
  (Infinite.natEmbedding F).injective.comp Fin.val_injective
def lab (m n : ℕ) := labels (m := m) (n := n) nodes nodes node_inj node_inj
theorem ord_inj : Function.Injective (@ordinary m) :=
  (Fin.succ_injective _).comp (Fin.succ_injective _)
theorem ord_a (i : Fin m) : (lab m n).a ≠ ordinary i := (Fin.succ_ne_zero _).symm
theorem ord_b (i : Fin m) : (lab m n).b ≠ ordinary i := by
  change (0 : Fin (m+1)).succ ≠ i.succ.succ
  exact (Fin.succ_injective _).ne (Fin.succ_ne_zero i).symm

theorem odd_cast (a : ℕ) : (a : F) = if a%2 = 1 then 1 else 0 := by
  have h : (a : F) = ((a%2 : ℕ) : F) := by
    calc
      _ = ((a%2 + 2*(a/2) : ℕ) : F) := by rw [Nat.mod_add_div]
      _ = _ := by simp [show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2]
  rw [h]
  rcases show a%2 = 0 ∨ a%2 = 1 by omega with e|e <;> simp [e]

/-- Nonvertical polygonal walks. Independent edges may cross repeatedly.
    Only ordinary B-stars require a clean local rotation. -/
structure Drawing (m n : ℕ) where
  pos : Place 2 m n
  injective : Function.Injective pos
  pieces : Cell m n → List Segment
  path : ∀ e, live (lab m n) e → Walk (pos (src e)) (pos (dst e)) (pieces e)
  regular : ∀ e f, Free (lab m n) e f →
    ∀ s ∈ pieces e, ∀ t ∈ pieces f, Segment.Separate s t
  rotation : Fin m → Equiv.Perm (Row n)
  spokes : ∀ i j k, j ≠ k →
    Pair (pieces (ordinary i,j)) (pieces (ordinary i,k))
      (decide ((rotation i).symm j < (rotation i).symm k))

namespace Drawing
variable (P : Drawing m n)

def total := ∑ e, ∑ f, if Free (lab m n) e f then number (P.pieces e) (P.pieces f) else 0

def odd (e f : Cell m n) : Bool :=
  decide (Free (lab m n) e f ∧ number (P.pieces e) (P.pieces f) % 2 = 1)

theorem odd_symm (e f) : P.odd e f = P.odd f e := by
  have h : Free (lab m n) e f ↔ Free (lab m n) f e := by
    unfold Free Mixed
    simp only [ne_comm (a := f.1) (b := e.1), ne_comm (a := f.2) (b := e.2)]
    tauto
  simp only [odd, h, number_symm (P.pieces e) (P.pieces f)]

def matrix (e f : Cell m n) : F :=
  if live (lab m n) e ∧ live (lab m n) f then interaction F (P.pieces e) (P.pieces f) else 0

theorem dead (e f) (h : Phantom (lab m n) e ∨ Phantom (lab m n) f) : P.matrix e f = 0 := by
  exact if_neg (fun a => h.elim a.1 a.2)

theorem active (e f) (h : Free (lab m n) e f) :
    P.matrix e f = if P.odd e f then 1 else 0 := by
  rw [matrix,if_pos ⟨h.2.2.1,h.2.2.2.1⟩,interaction_eq F (P.regular e f h),odd_cast]
  simp [odd,h]

theorem order (i : Fin m) (j k : Row n) (h : j ≠ k) :
    P.matrix (ordinary i,j) (ordinary i,k) =
      if (P.rotation i).symm j < (P.rotation i).symm k then 1 else 0 := by
  have a (t : Row n) : live (lab m n) (ordinary i,t) := by
    simp [live, (ord_a (n := n) i).symm, (ord_b (n := n) i).symm]
  rw [matrix, if_pos ⟨a j,a k⟩, (P.spokes i j k h).value F]
  simp

theorem contraction {A} (bal : Balanced (lab m n) A) (cl : Clean (lab m n) A) :
    ∑ e, ∑ f, A e f * P.matrix e f = 0 := by
  apply grid_contract (lab m n) A P.matrix bal cl
    (fun i f => potA F (P.pos (source i)) (P.pieces f))
    (fun j f => potA F (P.pos (target j)) (P.pieces f))
    (fun i e => potB F (P.pos (source i)) (P.pieces e))
    (fun j e => potB F (P.pos (target j)) (P.pieces e))
    rfl rfl rfl rfl
  · intro e f h
    rcases h with h|h <;> simp [matrix,h]
  · intro e f he hf
    rw [matrix,if_pos ⟨he,hf⟩, telescopeBoth F (P.path e he) (P.path f hf),← add_assoc]
    rfl

theorem lower (hm : 0 < m) (hn : 0 < n) :
    Harborth.MainConjecture.H 2 m n ≤ P.total / 2 := by
  obtain ⟨c,D,hv,hh,hc⟩ := enumerate (lab m n) P.odd P.odd_symm
    (fun e f h => (of_decide_eq_true h).1)
  have data : Data (lab m n) D ordinary P.rotation P.matrix :=
    ⟨hv, P.dead, fun e f h => (P.active e f h).trans (hh e f).symm, P.order⟩
  let R : RibbonData (lab m n) D :=
    ⟨ordinary,ord_inj,ord_a,ord_b,P.rotation,fun A bal cl => by
      rw [← decompose ord_inj ord_a ord_b data cl]
      exact P.contraction bal cl⟩
  apply (two_lower R hm hn).trans
  suffices 2*c ≤ P.total by omega
  rw [← hc]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
  simp only [odd,decide_eq_true_eq]
  by_cases h : Free (lab m n) e f
  · simp only [h, true_and, if_true]; split <;> omega
  · simp [h]

#print axioms lower
end Drawing
end
end Harborth.Two.GridModel
