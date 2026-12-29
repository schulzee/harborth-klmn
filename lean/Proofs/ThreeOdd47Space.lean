import ThreeOdd47DiagR

/-! R96 Proposition 7.3 and Lemma 7.4. -/
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem diag_direct (hs : Lift G S) (hm : M G (wz * S.A.r 0 * S.B.r 0) = 0)
    (hz : ordered G S.direct = 0) : diag S.direct = 0 := by
  have h := (diag_R G (bound_direct hs) hz).symm.trans
    ((diag_mask G (bound_direct hs)).trans (mixed_iso hs hs hm))
  apply diag_of_grid _ (extract (fun p => atPair p p S.direct) h)
  refine span_mono ?_ (bound_direct hs)
  intros; omega

theorem RawSpace.checked {W} (hw : RawSpace G W) : Space G W where
  size := hw.size
  finite := hw.finite
  isotropic f hf g hg := by
    let p : W := ⟨f,hf⟩
    let q : W := ⟨g,hg⟩
    change pairing G (ordered G p.val) (ordered G q.val) = 0
    rw [hw.present p,hw.present q]
    exact pair_iso (hw.lift p) (hw.lift q) (hw.mixed p q) (hw.mixed q p)
  present f hf := ⟨_,hw.lift ⟨f,hf⟩,hw.present ⟨f,hf⟩⟩
  zero f hf hz := by
    let p : W := ⟨f,hf⟩
    have eq : f = (hw.sys p).direct := hw.present p
    rw [eq] at hz ⊢
    exact diag_direct (hw.lift p) (hw.mixed p p) hz

theorem space_of_raw (raw : RawGoal) : SpaceGoal := by
  intro a b ha hb G
  obtain ⟨W,⟨h⟩⟩ := raw ha hb G
  exact ⟨W,h.checked⟩

#print axioms diag_direct
#print axioms space_of_raw
end
end Harborth.ThreeOdd47.Slot
