import NineTarget
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K}
    {q δ : ℕ} {M : Mask} {O : Finset Ix} {j : Ix} {Q : Fin q → K}
set_option maxHeartbeats 1400000

lemma raw_zero (u : Ix → K) (δ : ℕ) (Q : Fin q → K) (r : Fin 2) (j : Ix)
    (z : ∀ i, i ≠ j → (∑ e, Q e * u i ^ e.val) ≠ 0 → M i j = false) :
    raw u M δ Q r j = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : i = j
  · subst i; simp [CharTwo.add_self_eq_zero]
  by_cases p : (∑ e, Q e * u i ^ e.val) = 0
  · simp [p]
  simp [z i h p]

theorem root_kernel (hu : Function.Injective u) (cap : δ+(q-1)+2 ≤ 7)
    (g : Gauge M (univ.filter fun i => (∑ e, Q e * u i ^ e.val) = 0) O) :
    Kernel u M O δ Q := by
  obtain ⟨a,b,e⟩ := g
  intro r
  obtain ⟨x,y,t⟩ := raw_residual hu M a b Q r cap
  refine ⟨x,y,fun j hj => ?_⟩
  apply CharTwo.add_eq_zero.mp
  rw [← t]
  apply raw_zero
  intro i ij nz
  simp [residual,e i j ij (by simpa using nz) hj]

lemma target_repr (hu : Function.Injective u) (cap : δ+(q-1)+2 ≤ 7)
    {a b : Ix → Bool}
    (g : ∀ i k, i ≠ k → i ∉ (∅ : Finset Ix) → k ∉ insert j O → M i k = (a i ^^ b k))
    (r : Fin 2) :
    ∃ x y : K, ∀ k, k ∉ O →
      raw u M δ Q r k + (x + u k*y) =
        if k = j then raw u (residual M a b) δ Q r j else 0 := by
  obtain ⟨x,y,t⟩ := raw_residual hu M a b Q r cap
  refine ⟨x,y,fun k hk => ?_⟩
  rw [← t]
  split
  · subst k; rfl
  rename_i ne
  apply raw_zero
  intro i ik _
  simp [residual,g i k ik (notMem_empty _) (by simp [hk,ne])]

lemma target_kernel_iff (hu : Function.Injective u) (cap : δ+(q-1)+2 ≤ 7)
    {a b : Ix → Bool}
    (g : ∀ i k, i ≠ k → i ∉ (∅ : Finset Ix) → k ∉ insert j O → M i k = (a i ^^ b k))
    (hj : j ∉ O) (ho : O.card ≤ 1) :
    Kernel u M O δ Q ↔ ∀ r, raw u (residual M a b) δ Q r j = 0 := by
  constructor
  · intro ker r
    obtain ⟨x,y,e⟩ := kernel_residual hu M a b ker cap r
    have f (k : Ix) (hk : k ∉ insert j O) : x + u k*y = 0 := by
      rw [← e k (fun h => hk (mem_insert_of_mem h))]
      apply raw_zero
      intro i ik _
      simp [residual,g i k ik (notMem_empty _) hk]
    have bd : (insert j O).card ≤ 3 := by rw [card_insert_of_notMem hj]; omega
    obtain ⟨z,p⟩ := bit_affine hu (fun _ => false) (insert j O) bd 0 x y 0
      (fun k hk => by simpa using f k hk)
    rw [e j hj,p]; simp
  intro v r
  obtain ⟨x,y,e⟩ := target_repr (δ:=δ) (Q:=Q) hu cap g r
  exact ⟨x,y,fun k hk => CharTwo.add_eq_zero.mp (by rw [e k hk,v r]; simp)⟩

lemma fix_col {a b : Ix → Bool}
    (g : ∀ i k, i ≠ k → i ∉ (∅ : Finset Ix) → k ∉ insert j O → M i k = (a i ^^ b k))
    (z : Bool) (eq : ∀ i, i ≠ j → residual M a b i j = z) : Gauge M ∅ O := by
  refine ⟨a,fun k => if k = j then b j ^^ z else b k,?_⟩
  intro i k ik _ ko
  dsimp only
  by_cases kj : k = j
  · subst k
    rw [if_pos rfl,← eq i ik]
    unfold residual
    generalize M i j = r
    cases r <;> cases a i <;> cases b j <;> rfl
  rw [if_neg kj]
  exact g i k ik (notMem_empty _) (by simp [kj,ko])

theorem target_nonzero [Algebra (ZMod 2) K] [NeZero q]
    (ind : AlgebraicIndependent (ZMod 2) u) (cap : δ+(q-1)+2 ≤ 7) (ho : O.card ≤ 1)
    (g : Gauge M ∅ (insert j O)) (ne : ¬ Gauge M ∅ O) :
    ¬ Kernel u M O δ (Pi.single 0 1 : Fin q → K) := by
  obtain ⟨a,b,e⟩ := g
  have hj : j ∉ O := by intro h; exact ne ⟨a,b,by simpa [h] using e⟩
  rw [target_kernel_iff ind.injective cap e hj ho]
  have exists_bit (z : Bool) : ∃ i, i ≠ j ∧ residual M a b i j = z := by
    by_contra! h
    apply ne
    refine fix_col e (!z) fun i ij => ?_
    specialize h i ij
    cases u' : residual M a b i j <;> cases z <;> simp_all
  obtain ⟨i,ij,p⟩ := exists_bit true
  obtain ⟨k,kj,v⟩ := exists_bit false
  exact fun z => target_ne ind _ _ _ _ _ ij kj p v (z 0)

#print axioms root_kernel
#print axioms target_repr
#print axioms target_kernel_iff
#print axioms target_nonzero
end
end Harborth.EvenStage.Nine
