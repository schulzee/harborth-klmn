import Even47KeysVert
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

theorem total_flip {z : Powers} (hz : totalBox a d i z) : totalBox a d i z.flip := by
  simp only [Powers.flip,totalBox] at *;omega

theorem total_rev (h : J ∈ spanOf (totalBox a d i)) (e : Powers) :
    decode a d e (rev J) = decode a d e.flip J := by
  change decode a d e (flipMap a d J) = _
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨f,hf,rfl⟩ := he
    change decode a d e (rev (mono f)) = _
    rw [rev_mono,decode_total _ _ (total_flip hf),decode_total _ _ hf]
    have iff : e = f.flip ↔ e.flip = f :=
      ⟨fun h => congrArg Powers.flip h, fun h => congrArg Powers.flip h⟩
    split <;> split <;> first | rfl | tauto
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,hx]

def pick (P : Powers → Prop) (e : Powers) :=
  P e ∧ (¬ P e.flip ∨ Nat.pair e.u e.s < Nat.pair e.v e.y)

theorem pick_flip {P : Powers → Prop} {e : Powers} (h : P e ∨ P e.flip) (hne : e.flip ≠ e) :
    pick P e.flip ↔ ¬pick P e := by
  have n : Nat.pair e.u e.s ≠ Nat.pair e.v e.y := by
    intro eq
    obtain ⟨hu,hs⟩ := Nat.pair_eq_pair.mp eq
    apply hne
    cases e
    simp only [Powers.flip,Powers.mk.injEq]
    exact ⟨hu.symm,hs.symm,hu,hs⟩
  unfold pick
  change (P e.flip ∧ (¬ P e ∨ Nat.pair e.v e.y < Nat.pair e.u e.s)) ↔ _
  rcases lt_or_gt_of_ne n with hlt|hgt
  · simp only [hlt,not_lt_of_ge hlt.le]; tauto
  · simp only [hgt,not_lt_of_ge hgt.le]; tauto

theorem next_half {ha : 0 < a} (sh : Shape (i+1) Q) (orig : wSlot a d ^ i * J ∈ W D ha)
    (eq : J = wSlot a d * Q) (tests : HorizontalTests D J) (sym : rev Q = Q) (alt : AltRows Q) :
    ∃ N ∈ spanOf (safe a d), N + rev N = Q ∧ H D (wz a d * Q * N) = 0 := by
  classical
  let S := (terms a d (i+1)).filter fun z => z.flip ≠ z
  let f := fun z => decode a d z Q
  let P := fun z => f z = 0 ∨ nextSide a d z
  let T := S.filter (pick P)
  let N : Slot a d := ∑ z ∈ T, f z • mono z
  have fs (z : Powers) : f z.flip = f z :=
    (total_rev sh.box z).symm.trans (congrArg (decode a d z) sym)
  have ht (z : Powers) (hz : z ∈ S) : z.flip ∈ T ↔ z ∉ T := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hz
    have hf : z.flip ∈ S := mem_filter.mpr ⟨mem_terms.mpr (total_flip (mem_terms.mp hm)),Ne.symm hn⟩
    have hh : P z ∨ P z.flip := by
      by_cases h : f z = 0
      · exact .inl (.inl h)
      exact (choose_half _ _ (sh.caps z.u z.v) (s:=z.s) (y:=z.y) h).imp
        (fun t => Or.inr t) (fun t => Or.inr t)
    simp [T,hz,hf,pick_flip hh hn]
  have hn : N + rev N = ∑ z ∈ S, f z • mono z := by
    change N + flipMap a d N = _
    have hr : flipMap a d N = ∑ z ∈ S with ¬pick P z, f z • mono z := by
      unfold N
      rw [map_sum]
      refine sum_bij' (fun e _ => e.flip) (fun e _ => e.flip) ?_ ?_
        (by intros; rfl) (by intros; rfl) ?_
      · intro z hz
        have hh := (mem_filter.mp hz).1
        obtain ⟨hm,hw⟩ := mem_filter.mp hh
        have hf : z.flip ∈ S := mem_filter.mpr ⟨mem_terms.mpr (total_flip (mem_terms.mp hm)),Ne.symm hw⟩
        exact mem_filter.mpr ⟨hf,fun t => (ht z hh).mp (mem_filter.mpr ⟨hf,t⟩) hz⟩
      · intro z hz
        exact (ht z (mem_filter.mp hz).1).mpr (fun t => (mem_filter.mp hz).2 (mem_filter.mp t).2)
      · intro z _
        rw [map_smul,fs]
        exact congrArg (f z • ·) (rev_mono z)
    rw [hr]
    exact sum_filter_add_sum_filter_not S (pick P) _
  have hsafe (z : Powers) (nz : f z ≠ 0) : safe a d z := by
    have := (sh.caps z.u z.v).bounds (s:=z.s) (y:=z.y) nz
    unfold safe; omega
  refine ⟨N,?_,hn.trans ?_,?_⟩
  · apply Submodule.sum_mem;intro z _
    by_cases nz : f z = 0
    · rw [nz,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (mon_mem _ (hsafe z nz))
  · let U := (terms a d (i+1)).filter fun z => ¬z.flip ≠ z
    have dec : (∑ z ∈ S, f z • mono z) + (∑ z ∈ U, f z • mono z) = Q :=
      (sum_filter_add_sum_filter_not _ (fun z : Powers => z.flip ≠ z)
        (fun z => f z • mono z)).trans (restore sh.box)
    have z : ∑ z ∈ U, f z • (mono z : Slot a d) = 0 := by
      apply fixed_vanish
      · intro z hz
        have hz' := mem_terms.mp (mem_filter.mp hz).1
        have hh := not_not.mp (mem_filter.mp hz).2
        refine ⟨⟨.box,?_⟩,hh⟩
        cases z
        simp only [Powers.flip,Powers.mk.injEq,allowed,totalBox] at *
        omega
      · intro b r
        have ez := alt.2 r b
        rw [← dec,← hn,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply] at ez
        change (N b r b r + N b r b r) + _ = 0 at ez
        rwa [CharTwo.add_self_eq_zero,zero_add] at ez
    rwa [z,add_zero] at dec
  · unfold N
    rw [mul_sum,map_sum]
    apply sum_eq_zero; intro z hz
    by_cases nz : f z = 0
    · simp [nz]
    rw [mul_smul_comm,map_smul,next_test sh orig eq tests (hsafe z nz)
      ((mem_filter.mp hz).2.1.resolve_left nz),smul_zero]

#print axioms next_half
end
end Harborth.Even47.Ordered
