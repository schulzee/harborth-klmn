import Harborth.OddGrid.Final
import Harborth.Count.Odd.Equal

/-!
# Injectivity for an odd grid: Admissible
Paper: Section `sec:odd`, Proposition `prop:inj`.
Main result: `admissible_bound`, the dimension of an admissible space (Theorem `thm:count`).
-/

namespace Harborth.OddGrid.Slot
open Module
variable {a b : ℕ} {G : B1 a b 1}

theorem lift_zero (tr : TransferGoal) (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : System a b} (hs : Lift G S) (hm : M G (wz * S.A.r 0 * S.B.r 0) = 0)
    (hz : ordered G S.direct = 0) : S.direct = 0 := by
  have step : Closed G (Next G) := by
    intro f hf _ vanish
    obtain ⟨T,hT,rfl⟩ := prepare_next hf vanish
    exact tr ha hb G T hT
  have hd := diag_direct hs hm hz
  have ent := tr ha hb G S (direct_prepared hs hz hd)
  have h := entry_zero G _ step _ ent (rev_J S) (by rw [← direct_sum,map_add,hz,ordered_rev G _ hz,add_zero])
  rw [← direct_sum] at h
  have hr := (CharTwo.add_eq_zero.mp h).symm
  obtain ⟨p,hp,eq⟩ := symmetric_half hs hr hd
  have bound := bound_direct hs
  rw [eq] at hz bound
  have prep := sym_prepared (Or.inl (correct_lift hs hp)) rfl hz bound
  have r := tr ha hb G _ prep
  rw [← eq] at r hz
  exact entry_zero G _ step _ r hr hz

theorem admissible_bound (tr : TransferGoal) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : B1 a b 1) (W : Submodule (K a b) (Poly a b)) (sys : W → System a b)
    (lift : ∀ f, Lift G (sys f)) (present : ∀ f, f.val = (sys f).direct)
    (mixed : ∀ f g, M G (wz * (sys f).A.r 0 * (sys g).B.r 0) = 0) :
    finrank (K a b) W ≤ (crossings G).card := by
  apply direct_rank (V:=↥W) G ((ordered G).comp W.subtype)
  · apply (injective_iff_map_eq_zero _).mpr
    intro f h
    change ordered G f.val = 0 at h
    rw [present f] at h
    exact Subtype.ext ((present f).trans (lift_zero tr ha hb (lift f) (mixed f f) h))
  · intro f g
    change pairing G (ordered G f.val) (ordered G g.val) = 0
    rw [present f,present g]
    exact pair_iso (lift f) (lift g) (mixed f g) (mixed g f)

end Harborth.OddGrid.Slot
