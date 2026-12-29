import NineMatchCommon

/-! Nine-node case of §8: a relation on two collapsed source lists forces
a unique exceptional node away from both centres. -/
namespace Harborth.EvenStage.Nine
variable {K : Type} [Field K] [CharP K 2] {ι : Type}
  {M : ι → Mask} {O : Finset Ix} {a b c d : Ix}

private lemma shift {A B x r s α β u v p q : K} (ne : A ≠ B)
    (ha : s * (B-A) * q = α + A * β) (hb : r * (A-B) * p = α + B * β)
    (h : r * (A-x) * u + s * (B-x) * v = α + x * β) :
    r * (A-x) * (u-p) = s * (B-x) * (v-q) := by
  have h0 : r * (A-x) * (u-p) + s * (B-x) * (v-q) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination (A-B) * h - (x-B) * ha - (A-x) * hb
  simpa only [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left h0)

private lemma bit_sub {u v : Bool} (ne : u ≠ v) :
    (u.toNat : K) - v.toNat = 1 := by
  cases u <;> cases v <;> simp_all [CharTwo.neg_eq]

private lemma surviving (ho : O.card ≤ 1) (ne : a ≠ b) :
    ∃ i, i ∉ O ∧ (i = a ∨ i = b) := by
  by_cases ha : a ∈ O
  · exact ⟨b, fun hb => ne (Finset.card_le_one.mp ho a ha b hb), .inr rfl⟩
  exact ⟨a,ha,.inl rfl⟩

omit [Field K] [CharP K 2] in
private lemma event (e : Edge M O a b) (x : Ix → K) (A : K)
    (ha : ∀ i, x i = A ↔ i = a ∨ i = b) (p : ι → Bool) :
    ∃ k j, j ∉ O ∧ x j ≠ A ∧ (M k a j ^^ M k b j) ≠ p k := by
  obtain ⟨_, k,j,l,hj,hl,aj,bj,al,bl,ne⟩ := e
  by_cases h : (M k a j ^^ M k b j) = p k
  · exact ⟨k,l,hl,fun eq => ((ha l).mp eq).elim al.symm bl.symm, fun g => ne (h.trans g.symm)⟩
  exact ⟨k,j,hj,fun eq => ((ha j).mp eq).elim aj.symm bj.symm,h⟩

private lemma center {F G : Ix → K} (x : Ix → K) (A B : K)
    (nz : ∀ j, x j ≠ A → F j ≠ 0) (zero : ∀ j, x j = B → G j = 0)
    (p q : ι → Bool) (v : ι → Ix → Bool)
    (rel : ∀ k j, j ∉ O → F j * (((M k a j ^^ M k b j).toNat : K) - (p k).toNat) =
      G j * (((v k j).toNat : K) - (q k).toNat))
    {k : ι} {j : Ix} (hj : j ∉ O) (h : x j ≠ A) (diff : (M k a j ^^ M k b j) ≠ p k) :
    G j ≠ 0 ∧ x j ≠ B ∧ F j = G j := by
  have z := rel k j hj
  rw [bit_sub diff,mul_one] at z
  have neq : v k j ≠ q k := fun e => nz j h (by simpa [e] using z)
  rw [bit_sub neq,mul_one] at z
  exact ⟨z ▸ nz j h, fun e => nz j h (z.trans (zero j e)),z⟩

omit [CharP K 2] in
private lemma unique_node {A B r s u v : K} (ne : A ≠ B) (nr : r ≠ 0)
    (e : r * (A-u) = s * (B-u)) (f : r * (A-v) = s * (B-v)) : u = v := by
  have z : r * (A-B) * (u-v) = 0 := by
    linear_combination (B-v) * e - (B-u) * f
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero nr (sub_ne_zero.mpr ne)))

theorem collision_ratio (e : Edge M O a b) (f : Edge M O c d) (ho : O.card ≤ 1)
    (x : Ix → K) (A B : K) (ne : A ≠ B)
    (ha : ∀ i, x i = A ↔ i = a ∨ i = b)
    (hb : ∀ i, x i = B ↔ i = c ∨ i = d)
    (r s : K) (rs : r ≠ 0 ∨ s ≠ 0)
    (aff : ∀ k, ∃ α β : K, ∀ j, j ∉ O →
      r * (A+x j) * (M k a j ^^ M k b j).toNat +
      s * (B+x j) * (M k c j ^^ M k d j).toNat = α + x j * β) :
    r ≠ 0 ∧ s ≠ 0 ∧ ∃ D j₀, Deviations M O a b D ∧ Deviations M O c d D ∧
      ∀ i ∈ D, x i ≠ A ∧ x i ≠ B ∧ x i = x j₀ := by
  obtain ⟨u,hu,eu⟩ := surviving ho e.1
  obtain ⟨v,hv,ev⟩ := surviving ho f.1
  let p := fun k => M k a v ^^ M k b v
  let q := fun k => M k c u ^^ M k d u
  let F := fun i => r * (A-x i)
  let G := fun i => s * (B-x i)
  have rel (k j) (hj : j ∉ O) :
      F j * (((M k a j ^^ M k b j).toNat : K) - (p k).toNat) =
      G j * (((M k c j ^^ M k d j).toNat : K) - (q k).toNat) := by
    obtain ⟨α,β,h⟩ := aff k
    have y := h u hu
    have z := h v hv
    rw [(ha u).mpr eu,CharTwo.add_self_eq_zero,mul_zero,zero_mul,zero_add] at y
    rw [(hb v).mpr ev,CharTwo.add_self_eq_zero,mul_zero,zero_mul,add_zero] at z
    have at_j := h j hj
    apply shift (α:=α) (β:=β) ne <;> simp only [CharTwo.sub_eq_add] <;> assumption
  have left (nr : r ≠ 0) :=
    @center K _ _ ι M O a b F G x A B
      (fun j h => mul_ne_zero nr (sub_ne_zero.mpr h.symm)) (fun j h => by simp [G,h])
      p q (fun k j => M k c j ^^ M k d j) rel
  have right (ns : s ≠ 0) :=
    @center K _ _ ι M O c d G F x B A
      (fun j h => mul_ne_zero ns (sub_ne_zero.mpr h.symm)) (fun j h => by simp [F,h])
      q p (fun k j => M k a j ^^ M k b j) (fun k j hj => (rel k j hj).symm)
  have nr : r ≠ 0 := by
    rcases rs with nr | ns
    · exact nr
    obtain ⟨k,j,hj,h,diff⟩ := event f x B hb q
    exact fun z => (right ns hj h diff).1 (by simp [F,z])
  obtain ⟨k,j,hj,h,diff⟩ := event e x A ha p
  obtain ⟨nz,hB,eq⟩ := left nr hj h diff
  have ns : s ≠ 0 := fun z => nz (by simp [G,z])
  classical
  let D := Finset.univ.filter fun i =>
    i ∉ O ∧ a ≠ i ∧ b ≠ i ∧ (fun k => M k a i ^^ M k b i) ≠ p
  have defn (i : Ix) : i ∈ D ↔
      i ∉ O ∧ a ≠ i ∧ b ≠ i ∧ (fun k => M k a i ^^ M k b i) ≠ p := by simp [D]
  refine ⟨nr,ns,D,j,⟨p,defn⟩,⟨q,?_⟩,?_⟩
  · intro i
    rw [defn]
    constructor
    · rintro ⟨hi,ai,bi,di⟩
      obtain ⟨k',dk⟩ := Function.ne_iff.mp di
      have nx : x i ≠ A := fun g => ((ha i).mp g).elim ai.symm bi.symm
      obtain ⟨_,ny,_⟩ := left nr hi nx dk
      refine ⟨hi,fun e => ny ((hb i).mpr (.inl e.symm)),fun e => ny ((hb i).mpr (.inr e.symm)),?_⟩
      intro z
      have t := rel k' i hi
      rw [bit_sub dk,mul_one,show (M k' c i ^^ M k' d i) = q k' from congrFun z k',sub_self,
        mul_zero] at t
      exact mul_ne_zero nr (sub_ne_zero.mpr nx.symm) t
    · rintro ⟨hi,ci,di,gi⟩
      obtain ⟨k',dk⟩ := Function.ne_iff.mp gi
      have ny : x i ≠ B := fun g => ((hb i).mp g).elim ci.symm di.symm
      obtain ⟨_,nx,_⟩ := right ns hi ny dk
      refine ⟨hi,fun e => nx ((ha i).mpr (.inl e.symm)),fun e => nx ((ha i).mpr (.inr e.symm)),?_⟩
      intro z
      have t := rel k' i hi
      rw [bit_sub dk,mul_one,show (M k' a i ^^ M k' b i) = p k' from congrFun z k',sub_self,
        mul_zero] at t
      exact mul_ne_zero ns (sub_ne_zero.mpr ny.symm) t.symm
  · intro i hi
    obtain ⟨hi,ai,bi,di⟩ := (defn i).mp hi
    obtain ⟨k',dk⟩ := Function.ne_iff.mp di
    have nx : x i ≠ A := fun g => ((ha i).mp g).elim ai.symm bi.symm
    obtain ⟨_,ny,g⟩ := left nr hi nx dk
    exact ⟨nx,ny,unique_node ne nr g eq⟩
end Harborth.EvenStage.Nine
