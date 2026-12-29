import ThreeOdd47FirstBounds

/-! R96 §8, Step 7. The reversed shifted term gives allowed tests. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i p q : ℕ} {G : B1 a b 1} {S : System a b} {T : Tail a b}

def back (S : System a b) (i : ℕ) := rev (shift S.A (i+1)) + X 1 * rev (next S.B i)

def admissible (a b p q : ℕ) : Pred := fun x y s t =>
  ∃ d, x < a+d ∧ y < b+d+q ∧ s+d < a ∧ t+d < b+p ∧ t < b

/-- Common form for A, B and the central case. -/
theorem back_test {f : Poly a b}
    (dim : ∀ l, T.e l ∈ span a b (fun _ _ s t => s < a+p ∧ t < b+q))
    (pq : p+q ≤ 1)
    (van : ∀ l E, E ∈ span a b (fun x y s t =>
      x < a+l ∧ y < b+l+q ∧ s < a ∧ t < b+p ∧ (l=0 → t<b)) →
      M G (wz * T.r l * E) = 0)
    (hf : f ∈ span a b (admissible a b p q)) (r : ℕ) :
    M G (wz * shift T r * f) = 0 := by
  have tail (l g h : ℕ) (hg : g ≤ l) (hh : h ≤ l) :
      M G (wz * (mono g h 0 0 * T.r l) * f) = 0 := by
    apply span_test hf
    rintro x y s t ⟨d,hx,hy,hs,ht,ht'⟩
    rw [show wz * (mono g h 0 0 * T.r l) * mono x y s t =
      wz * T.r l * (mono g h 0 0 * mono x y s t) by ac_rfl,mono_mul,zero_add,zero_add]
    suffices ∀ j ≤ d, M G (wz * T.r (l+j) * mono (g+x) (h+y) (j+s) (j+t)) = 0 by
      simpa using this 0 (Nat.zero_le _)
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      apply van
      apply mono_mem
      omega
    | of_succ j hj ih =>
      have k : M G (wz * T.e (l+j) * mono (g+x) (h+y) (j+s) (j+t)) = 0 := by
        rw [mul_assoc,mul_comm (T.e _)]
        apply pre_free
        apply shift_mem (dim _)
        intros; omega
      rw [T.recurs (l+j),mul_add,add_mul,map_add,k,zero_add]
      convert ih using 2
      simp only [mono,v,pow_add,pow_one,Nat.add_assoc]; ring
  by_cases z : r = 0
  · subst r
    simpa [mono] using tail 0 0 0 le_rfl le_rfl
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  apply sum_eq_zero
  intro l _
  rw [tail l (l-r) l (Nat.sub_le _ _) le_rfl,nsmul_zero]

theorem next_mem {P : ℕ → Pred} {Q : Pred} (dim : ∀ l, T.e l ∈ span a b (P l))
    (i : ℕ) (k : ∀ l, i ≤ l → ∀ d x y s t, P (l+1+d) x y s t →
      Q (s+d) (t+d) (l-i+x) (l+y)) : rev (next T i) ∈ span a b Q := by
  unfold next rev
  rw [map_sum]
  apply Submodule.sum_mem
  intro l hl
  rw [map_nsmul]
  apply nmem
  have il := (mem_Ico.mp hl).1
  suffices ∀ d, rev (mono (l-i) l 0 0 * (v^d * T.r (l+1+d))) ∈ span a b Q by
    simpa only [pow_zero,one_mul,Nat.add_zero,rev] using this 0
  intro d
  obtain ⟨N,H⟩ := T.finite
  suffices ∀ j d, N ≤ l+1+d+j →
      rev (mono (l-i) l 0 0 * (v^d * T.r (l+1+d))) ∈ span a b Q from this N d (by omega)
  intro j
  induction j with
  | zero =>
    intro d hd
    simp [H _ (by omega : N ≤ l+1+d),rev]
  | succ j ih =>
    intro d hd
    rw [T.recurs (l+1+d),mul_add,← mul_assoc (v^d),← pow_succ,mul_add,rev,map_add]
    refine Submodule.add_mem _ ?_ (ih (d+1) (by omega))
    have m := dim (l+1+d)
    rw [v_pow]
    generalize T.e (l+1+d) = f at m ⊢
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,z,rfl⟩ := m
      rw [mono_mul,mono_mul,← rev,rev_mono]
      simp only [zero_add,add_comm d]
      exact mono_mem (k l il d _ _ _ _ z)
    | zero => simp
    | add _ _ _ _ i j => simp only [mul_add,map_add]; exact Submodule.add_mem _ i j
    | smul c _ _ i =>
      simp only [mul_smul_comm,map_smul]
      exact Submodule.smul_mem _ c i

theorem back_mem (h : Lift G S) (i : ℕ) (k : (p=0 ∧ q=1) ∨ (p=1 ∧ q=0)) :
    back S i ∈ span a b (admissible a b p q) := by
  rw [back,shift_next (stopA (.inl h)) i,rev,map_mul,rename_X,
    show flip 1 = 3 from rfl,← rev,
    show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],
    show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  refine Submodule.add_mem _ ?_ ?_
  · apply shift_mem (P:=fun x y s t => admissible a b p q x y s (1+t)) _ (by simp)
    apply next_mem h.dimA
    intro l hl d x y s t e
    unfold shapeA at e
    by_cases z : q=1 ∨ t<b
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩
  · apply shift_mem (P:=fun x y s t => admissible a b p q x (1+y) s t) _ (by simp)
    apply next_mem h.dimB
    intro l hl d x y s t e
    unfold shapeB at e
    by_cases z : q=1 ∧ s<a
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩

theorem back_central (h : Central G S) (i : ℕ) :
    back S i ∈ span a b (admissible a b 0 0) := by
  have z : next S.B i = 0 := by simp [next,zero_tail S.B h.dimB]
  rw [back,shift_next (stopA (.inr h)) i,z,rev,map_mul,rename_X,
    show flip 1 = 3 from rfl,← rev,show rev (0 : Poly a b) = 0 by simp [rev],mul_zero,add_zero,
    show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  apply shift_mem (P:=fun x y s t => admissible a b 0 0 x y s (1+t)) _ (by simp)
  apply next_mem h.dimA
  intro l hl d x y s t e
  exact ⟨d,by omega⟩

theorem back_zero (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (wz * totalX S r * back S i) = 0 := by
  rw [totalX,mul_add,add_mul,map_add]
  rcases H with h|h
  · have m := back_test (T:=S.A) (G:=G) (p:=0) (q:=1)
      (fun l => span_mono (by unfold shapeA; intros; omega) (h.dimA l))
      (by decide) (fun l E k => h.vanA l E (span_mono (by unfold testA; intros; omega) k))
      (back_mem h i (.inl ⟨rfl,rfl⟩)) r
    have n := back_test (T:=S.B) (G:=G) (p:=1) (q:=0)
      (fun l => span_mono (by unfold shapeB; intros; omega) (h.dimB l))
      (by decide) (fun l E k => h.vanB l E (span_mono (by unfold testB; intros; omega) k))
      (back_mem h i (.inr ⟨rfl,rfl⟩)) r
    rw [m,n,add_zero]
  · have m := back_test (T:=S.A) (G:=G) (p:=0) (q:=0)
      (fun l => span_mono (by intros; omega) (h.dimA l))
      (by decide) (fun l E k => h.vanA l E (span_mono (by intros; omega) k))
      (back_central h i) r
    rw [m]
    simp [shift,zero_tail S.B h.dimB]

#print axioms back_zero
end
end Harborth.ThreeOdd47.Slot.First
