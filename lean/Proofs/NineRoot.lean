import NineRootRaw

/-! Kernel-root and converse on a single source. -/
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {u : Ix → K}
set_option maxHeartbeats 1200000

omit [CharP K 2] in
lemma affine_unique {x y a b c d : K} (xy : x ≠ y)
    (p : a + x*b = c + x*d) (q : a + y*b = c + y*d) : a = c ∧ b = d := by
  have eq : b = d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination p - q
  exact ⟨by rw [eq] at p; exact add_right_cancel p,eq⟩

omit [CharP K 2] in
lemma bit_affine (hu : Function.Injective u) (f : Ix → Bool) (O : Finset Ix)
    (ho : O.card ≤ 3) (x a b c : K)
    (e : ∀ j, j ∉ O → a + u j * b = c * (x + u j) * (f j).toNat) :
    ∃ z : Bool, ∀ j, a + u j * b = c * (x + u j) * z.toNat := by
  have h : (univ : Finset Bool).card < (univ \ O).card := by
    have t := card_sdiff_add_card_eq_card (subset_univ O)
    simp only [card_univ,Fintype.card_bool,Ix,Fintype.card_fin] at t ⊢
    omega
  obtain ⟨i,hi,k,hk,ne,t⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) h
    (fun _ _ => mem_univ _)
  have p := e i (mem_sdiff.mp hi).2
  have q := e k (mem_sdiff.mp hk).2
  rw [← t] at q
  have eq (v : K) : c * (x + v) * (f i).toNat =
      c*x*(f i).toNat + v*(c*(f i).toNat) := by ring
  obtain ⟨r,s⟩ := affine_unique (hu.ne ne) (p.trans (eq _)) (q.trans (eq _))
  exact ⟨f i,fun j => by rw [r,s,eq]⟩

omit [CharP K 2] in
lemma same_bit {a b : Bool} (e : (a.toNat : K) = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

lemma second_source {S : Finset Ix} (hs : S.card ≤ 2) {i : Ix} (hi : i ∈ S) :
    ∃ k, i ≠ k ∧ ∀ l ∈ S, l ≠ i → l = k := by
  by_cases h : ∃ k ∈ S, i ≠ k
  · obtain ⟨k,hk,ik⟩ := h
    refine ⟨k,ik,fun l hl li => ?_⟩
    refine card_le_one.mp (show (S.erase i).card ≤ 1 by rw [card_erase_of_mem hi]; omega) l ?_ k ?_
    · exact mem_erase.mpr ⟨li,hl⟩
    · exact mem_erase.mpr ⟨ik.symm,hk⟩
  obtain ⟨k,ki⟩ := exists_ne i
  exact ⟨k,ki.symm,fun l hl li => (h ⟨l,hl,li.symm⟩).elim⟩

variable [Algebra (ZMod 2) K] {q : ℕ}

omit [CharP K 2] in
lemma node_ne (ind : AlgebraicIndependent (ZMod 2) u) (i : Ix) : u i ≠ 0 := by
  intro eq
  have h := ind.transcendental i
  rw [eq] at h
  exact h isAlgebraic_zero

lemma constant_row (ind : AlgebraicIndependent (ZMod 2) u)
    {M : Mask} {O : Finset Ix} (ho : O.card ≤ 1) {δ : ℕ} {Q : Fin q → K}
    (ker : Kernel u M O δ Q) {S : Finset Ix} (hs : S.card ≤ 2)
    (off : ∀ i j, i ≠ j → i ∉ S → j ∉ O → M i j = false)
    (i : Ix) (hi : i ∈ S) (ne : (∑ e, Q e * u i ^ e.val) ≠ 0) :
    ∃ z : Bool, ∀ j, i ≠ j → j ∉ O → M i j = z := by
  obtain ⟨k,ik,e⟩ := second_source hs hi
  obtain ⟨a,b,h⟩ := ker 1
  obtain ⟨c,d,g⟩ := ker 0
  have r (j : Ix) (hj : j ∉ O) := isolate_raw u M δ Q i k j
    (fun l lj li lk => off l j lj (fun hl => lk (e l hl li)) hj)
  let t := entry u δ Q i * (u i-u k)
  have nz : t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (lagrangeWeight_ne_zero ind.injective i) (pow_ne_zero _ (node_ne ind i))) ne)
    (sub_ne_zero.mpr (ind.injective.ne ik))
  obtain ⟨z,w⟩ := bit_affine ind.injective (M i) O (by omega) (u i)
    (a-u k*c) (b-u k*d) t (fun j hj => by unfold t; rw [← r j hj,h j hj,g j hj]; ring)
  refine ⟨z,fun j ij hj => ?_⟩
  apply same_bit (K:=K)
  apply mul_left_cancel₀ (mul_ne_zero nz (mt CharTwo.add_eq_zero.mp (ind.injective.ne ij)))
  rw [← w]
  unfold t
  rw [← r j hj,h j hj,g j hj]
  ring

theorem kernel_root (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : Mask) (O : Finset Ix) (ho : O.card ≤ 1) (δ : ℕ) (Q : Fin q → K)
    (cap : δ+(q-1)+2 ≤ 7) (ker : Kernel u M O δ Q) (S : Finset Ix)
    (hs : S.card ≤ 2) (g : Gauge M S O) :
    Gauge M (S.filter fun i => (∑ e, Q e * u i ^ e.val) = 0) O := by
  obtain ⟨a,b,g⟩ := g
  have off (i j) (ij : i ≠ j) (hi : i ∉ S) (hj : j ∉ O) :
      residual M a b i j = false := by simp [residual,g i j ij hi hj]
  have r := constant_row ind ho (kernel_residual ind.injective M a b ker cap) hs off
  choose! z hz using r
  refine ⟨fun i => if i ∈ S then a i ^^ z i else a i,b,?_⟩
  intro i j ij hi hj
  by_cases h : i ∈ S
  · have t := hz i h (fun e => hi (mem_filter.mpr ⟨h,e⟩)) j ij hj
    dsimp only
    rw [if_pos h,← t]
    unfold residual
    generalize M i j = r'
    cases r' <;> cases a i <;> cases b j <;> rfl
  simpa only [if_neg h] using g i j ij h hj

#print axioms kernel_root
end
end Harborth.EvenStage.Nine
