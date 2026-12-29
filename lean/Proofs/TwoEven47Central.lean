import TwoEven47GridAPI
/-! R95 v2 Proposition 6.6, cases 3 and 4. The A correction lies on
the B fringe, and the reversed B correction lies on the A fringe. -/
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Ordered Even47.Path
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {z : ℕ → Slot a d}
open Grid
set_option maxHeartbeats 950000

private theorem tail_delta {e : ℕ → Slot a d} (h : ∀ i, 0 < i → e i = z i) :
    tail j 0 e + (e 0 + z 0) = tail j 0 z := by
  simp only [tail,Nat.sub_zero,sum_range_succ',zero_add,pow_zero,one_mul,h _ (Nat.succ_pos _)]
  have h0 : e 0 + e 0 = 0 := by
    funext q p t r
    exact CharTwo.add_self_eq_zero _
  rw [add_assoc,← add_assoc (e 0),h0,zero_add]

private theorem mono_test {P : Powers → Prop} {J L : Slot a d}
    (h : ∀ f, P f → M D (J * mono f) = 0) (hl : L ∈ spanOf P) :
    M D (J * L) = 0 := by
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    exact h f hf
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

private theorem left_fringe {J L : Slot a d} (h : J ∈ BSpace a d) (g : L ∈ center D) :
    form D J L = 0 := by
  have h' : J ∈ coreSpace a d ⊔ BSpace a d := Submodule.mem_sup_right h
  have sub : center D ≤ LinearMap.ker (form D J) := by
    refine sup_le ?_ ?_
    · intro v hv
      exact LinearMap.mem_ker.mpr (Grid.free D h' ((show coreSpace a d ⊔ middleA D ≤
        coreSpace a d ⊔ ASpace a d from sup_le_sup le_rfl inf_le_left) hv))
    · intro v hv
      exact LinearMap.mem_ker.mpr (B_test hv h')
  exact LinearMap.mem_ker.mp (sub g)

private theorem right_fringe {J L : Slot a d} (h : J ∈ center D) (g : L ∈ ASpace a d) :
    form D J L = 0 := by
  have g' : L ∈ coreSpace a d ⊔ ASpace a d := Submodule.mem_sup_right g
  have free' : coreSpace a d ⊔ BSpace a d ≤ LinearMap.ker ((form D).flip L) :=
    by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.flip_apply]
      exact Grid.free D hx g'
  have mid : middleA D ≤ LinearMap.ker ((form D).flip L) :=
    by
      intro x hx
      rw [LinearMap.mem_ker,LinearMap.flip_apply]
      exact A_test hx (Submodule.mem_sup_left g')
  have sub : center D ≤ LinearMap.ker ((form D).flip L) :=
    sup_le (sup_le (le_sup_left.trans free') mid) (inf_le_left.trans (le_sup_right.trans free'))
  simpa only [LinearMap.flip_apply] using LinearMap.mem_ker.mp (sub h)

theorem centralA (A : ReadyA D j z) (hj : 0 < j) (_ha : 2 ≤ a) (_hd : 2 ≤ d)
    {L : Slot a d} (hL : L ∈ center D) :
    M D (wz a d * tail j 0 z * rev L) = 0 := by
  have he : rev L ∈ spanOf (testA a d j 0) := by
    apply rev_span
    refine (show center D ≤ _ from sup_le (sup_le (lift_span ?_) (inf_le_left.trans
      (lift_span ?_))) (inf_le_left.trans (lift_span ?_))) hL
    all_goals simp only [testA,Powers.flip,core,fringeA,fringeB]; intros; omega
  have hc : A.e 0 + z 0 ∈ BSpace a d :=
    lift_span (P:=deltaA a d) (Q:=fringeB a d) (by unfold deltaA fringeB; intros; omega) A.correction
  rw [← tail_delta A.same,mul_add,add_mul,map_add,mono_test (A.tests 0 (Nat.zero_le _)) he,
    zero_add,via,left_fringe hc hL]

theorem centralB (B : ReadyB D j z) (hj : 0 < j) (_ha : 2 ≤ a) (_hd : 2 ≤ d)
    {L : Slot a d} (hL : L ∈ center D) :
    M D (wz a d * L * tail j 0 z) = 0 := by
  have he : L ∈ spanOf (testB a d j 0) := by
    refine (show center D ≤ _ from sup_le (sup_le (lift_span ?_) (inf_le_left.trans
      (lift_span ?_))) (inf_le_left.trans (lift_span ?_))) hL
    all_goals simp only [testB,core,fringeA,fringeB]; intros; omega
  have hc : rev (B.e 0 + z 0) ∈ ASpace a d := by
    apply rev_span
    refine lift_span (P:=deltaB a d) ?_ B.correction
    simp only [deltaB,fringeA,Powers.flip]; intros; omega
  rw [← tail_delta B.same,mul_add,map_add,mul_right_comm (wz a d) L (tail j 0 B.e),
    mono_test (B.tests 0 (Nat.zero_le _)) he,zero_add]
  exact (via D L (rev (B.e 0 + z 0))).trans (right_fringe hL hc)

#print axioms centralA
#print axioms centralB
end
end Harborth.TwoEven47.Positive
