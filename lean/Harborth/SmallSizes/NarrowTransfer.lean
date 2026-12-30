import Harborth.SmallSizes.FirstDivision
import Harborth.OddGrid.Admissible

/-!
# Small sizes: the transfer if a half-size is one
If a half-size of an odd grid is one, the second remainder is zero and the quotient of the first
division is in the central box. Paper: Sections `sec:small` and `sec:odd`.
-/

namespace Harborth.OddGrid.Slot
open MvPolynomial Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

private theorem narrow_support (small : a = 1 ∨ b = 1) (h : Lift G S ∨ Central G S) :
    S.r 0 ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
  have stop : S.r 2 = 0 := by
    by_contra ne
    obtain ⟨m,hm⟩ := support_nonempty.mpr ne
    have u := span_iff.mp (r_mem h 2) m hm
    unfold shape at u
    omega
  rw [recurs S 0,recurs S 1,stop,mul_zero,add_zero]
  refine Submodule.add_mem _ (span_mono (by unfold shape; intros; omega) (e_mem h 0)) ?_
  rw [e,mul_add]
  exact Submodule.add_mem _
    (v_shift (A_mem h 1) (by unfold shapeA; intros; omega))
    (v_shift (B_mem h 1) (by unfold shapeB; intros; omega))

private theorem first_factor (ha : 1 ≤ a) (hb : 1 ≤ b) (p : Prepared G S) :
    eta ∣ S.J :=
  (First.conclude p (First.alternation p.kind) (First.squaresPos ha hb p)).1

theorem transferPos (ha : 1 ≤ a) (hb : 1 ≤ b) (G : B1 a b 1) (S : System a b)
    (p : Prepared G S) : Entry (Next G) S.J := by
  by_cases small : a = 1 ∨ b = 1
  case neg => exact First.transfer (by omega) (by omega) G S p
  have hx : xi ∣ S.J := by
    obtain ⟨T,q,_,j⟩ := Swap.prepared p
    obtain ⟨f,hf⟩ := first_factor hb ha q
    obtain ⟨g,rfl⟩ := (Swap.poly (a:=a) (b:=b)).surjective f
    refine ⟨g,Swap.poly.injective ?_⟩
    rw [map_mul Swap.poly,Swap.poly_xi,← j,hf]
  obtain ⟨g,hg⟩ := double_dvd hx (first_factor ha hb p)
  have sym : rev g = g := by
    apply mul_left_cancel₀ wz_ne
    rw [← rev_prod,← hg,rev_J]
  have c : g ∈ central a b := by
    have hr := narrow_support small p.kind
    have h : wz*g ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
      rw [← hg,System.J]
      exact Submodule.add_mem _ hr (span_rev hr (by intros; omega))
    apply span_iff.mpr
    intro m hm
    exact ⟨quotient_bound h m hm 0 a (fun _ u => u.1),
      quotient_bound h m hm 1 b (fun _ u => u.2.1),
      quotient_bound h m hm 2 a (fun _ u => u.2.2.1),
      quotient_bound h m hm 3 b (fun _ u => u.2.2.2)⟩
  refine ⟨g,hg,⟨nilTail a b,nilTail a b⟩,?_,g,c,sym,?_⟩
  · exact ⟨fun _ => Submodule.zero_mem _,fun _ => rfl,by simp [nilTail]⟩
  · simp [System.J,System.r,nilTail,rev]

open Module

theorem lift_zeroPos (ha : 1 ≤ a) (hb : 1 ≤ b)
    {S : System a b} (hs : Lift G S) (hm : M G (wz * S.A.r 0 * S.B.r 0) = 0)
    (hz : ordered G S.direct = 0) : S.direct = 0 := by
  have step : Closed G (Next G) := by
    intro f hf _ vanish
    obtain ⟨T,hT,rfl⟩ := prepare_next hf vanish
    exact transferPos ha hb G T hT
  have hd := diag_direct hs hm hz
  have ent := transferPos ha hb G S (direct_prepared hs hz hd)
  have h := entry_zero G _ step _ ent (rev_J S) (by rw [← direct_sum,map_add,hz,ordered_rev G _ hz,add_zero])
  rw [← direct_sum] at h
  have hr := (CharTwo.add_eq_zero.mp h).symm
  obtain ⟨p,hp,eq⟩ := symmetric_half hs hr hd
  have bound := bound_direct hs
  rw [eq] at hz bound
  have prep := sym_prepared (Or.inl (correct_lift hs hp)) rfl hz bound
  have r := transferPos ha hb G _ prep
  rw [← eq] at r hz
  exact entry_zero G _ step _ r hr hz

theorem admissible_boundPos (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G : B1 a b 1) (W : Submodule (K a b) (Poly a b)) (sys : W → System a b)
    (lift : ∀ f, Lift G (sys f)) (present : ∀ f, f.val = (sys f).direct)
    (mixed : ∀ f g, M G (wz * (sys f).A.r 0 * (sys g).B.r 0) = 0) :
    finrank (K a b) W ≤ (crossings G).card := by
  apply direct_rank (V:=↥W) G ((ordered G).comp W.subtype)
  · apply (injective_iff_map_eq_zero _).mpr
    intro f h
    change ordered G f.val = 0 at h
    rw [present f] at h
    exact Subtype.ext ((present f).trans (lift_zeroPos ha hb (lift f) (mixed f f) h))
  · intro f g
    change pairing G (ordered G f.val) (ordered G g.val) = 0
    rw [present f,present g]
    exact pair_iso (lift f) (lift g) (mixed f g) (mixed g f)

end
end Harborth.OddGrid.Slot
