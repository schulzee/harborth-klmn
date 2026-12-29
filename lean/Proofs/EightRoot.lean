import EightRootRaw

/-! Kernel-root and converse on a single source. -/
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Finset
noncomputable section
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

lemma source_raw (hu : Function.Injective u) {M : Mask} {O : Finset Ix} {i : Ix}
    {a b : Ix → Bool}
    (g : ∀ k j, k ≠ j → k ∉ ({i} : Finset Ix) → j ∉ O → M k j = (a k ^^ b j))
    (Q : Fin 2 → K) :
    ∃ x y : K, ∀ j, j ∉ O →
      entry u Q i * (u i + u j) * (residual M a b i j).toNat = raw u M Q j + (x + u j*y) := by
  obtain ⟨x,y,e⟩ := raw_residual hu M a b Q
  refine ⟨x,y,fun j hj => ?_⟩
  rw [← e]
  symm
  apply raw_one
  intro k ne ki
  simp [residual,g k j ne (by simpa using ki) hj]

lemma fix_row {M : Mask} {O : Finset Ix} {i : Ix} {a b : Ix → Bool}
    (g : ∀ k j, k ≠ j → k ∉ ({i} : Finset Ix) → j ∉ O → M k j = (a k ^^ b j))
    (z : Bool) (eq : ∀ j, i ≠ j → j ∉ O → residual M a b i j = z) :
    Gauge M ∅ O := by
  refine ⟨fun k => if k = i then a i ^^ z else a k,b,?_⟩
  intro k j kj _ hj
  dsimp only
  by_cases ki : k = i
  · subst k
    rw [if_pos rfl,← eq j kj hj]
    unfold residual
    generalize M i j = r
    cases r <;> cases a i <;> cases b j <;> rfl
  rw [if_neg ki]
  exact g k j kj (by simpa using ki) hj

variable [Algebra (ZMod 2) K]
omit [CharP K 2] in
lemma node_ne (ind : AlgebraicIndependent (ZMod 2) u) (i : Ix) : u i ≠ 0 := by
  intro eq
  have h := ind.transcendental i
  rw [eq] at h
  exact h isAlgebraic_zero

theorem kernel_root (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : Mask) (O : Finset Ix) (ho : O.card ≤ 1) (Q : Fin 2 → K) (h : Kernel u M O Q)
    (i : Ix) (g : Gauge M {i} O) : Q 0 + u i * Q 1 = 0 ∨ Gauge M ∅ O := by
  by_cases ev : Q 0 + u i * Q 1 = 0
  · exact .inl ev
  right
  obtain ⟨a,b,e⟩ := g
  obtain ⟨x,y,p⟩ := source_raw ind.injective e Q
  obtain ⟨s,t,k⟩ := h
  obtain ⟨z,w⟩ := bit_affine ind.injective (residual M a b i) O (by omega)
    (u i) (s+x) (t+y) (entry u Q i) (fun j hj => by rw [p j hj,k j hj]; ring)
  refine fix_row e z fun j ij hj => ?_
  have ne : entry u Q i ≠ 0 := mul_ne_zero (mul_ne_zero
    (lagrangeWeight_ne_zero ind.injective i) (pow_ne_zero _ (node_ne ind i))) ev
  apply same_bit (K:=K)
  apply mul_left_cancel₀ (mul_ne_zero ne (mt CharTwo.add_eq_zero.mp (ind.injective.ne ij)))
  rw [p j hj,k j hj,← w]
  ring

#print axioms kernel_root
end
end Harborth.EvenStage.Eight
