import EvenStageDelete
namespace Harborth.EvenStage
open Module
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m n a d L : ℕ}

private lemma separate {x : E} (z : ∀ φ : E →ₗ[K] K, φ x = 0) : x = 0 := by
  by_contra ne
  obtain ⟨φ,_,he⟩ := LinearMap.exists_extend_of_notMem
    (p := (⊥ : Submodule K E)) (v := x) (0 : (⊥ : Submodule K E) →ₗ[K] K)
    (by simpa using ne) 1
  exact one_ne_zero (he.symm.trans (z φ))

private lemma rect {B : Pairing K m n} (ho : orthogonal B)
    (r p : Fin m) (t i : Fin n) {C : EdgeVec K m n} (hc : cyclic C) :
    (∑ q, ∑ j, B p i q j * C q j) =
      (∑ q, ∑ j, B p t q j * C q j) - (∑ q, ∑ j, B r t q j * C q j) +
      (∑ q, ∑ j, B r i q j * C q j) := by
  have h := ho _ C ((path_root r t).2 p i) hc
  have h' : bil B (unit p i) C -
      (bil B (unit p t) C - bil B (unit r t) C + bil B (unit r i) C) = 0 := by
    simpa only [bil,root,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib] using h
  simpa only [unit_bil] using sub_eq_zero.mp h'

/-- Orthogonality on binary cycles implies orthogonality on weighted cycles.
Only one argument has to be projected, since the other is a rectangle. -/
theorem orth_extend (E : Type) [Field E] [Algebra K E]
    {B : Pairing K m n} (ho : orthogonal B) (r : Fin m) (t : Fin n) :
    orthogonal (fun p i q j => algebraMap K E (B p i q j)) := by
  intro A C ha hc
  let U (p : Fin m) (i : Fin n) := ∑ q, ∑ j, algebraMap K E (B p i q j) * C q j
  have hU (p i) : U p i = U p t - U r t + U r i := by
    apply sub_eq_zero.mp
    apply separate (K := K)
    intro φ
    have hcy : cyclic (fun q j => φ (C q j)) := by
      constructor
      · intro q; rw [← map_sum,hc.1,map_zero]
      · intro j; rw [← map_sum,hc.2,map_zero]
    have eq (x : K) (y : E) : φ (algebraMap K E x * y) = x * φ y := by
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
    simp only [map_sub,map_add,U,map_sum,eq]
    exact sub_eq_zero.mpr (rect ho r p t i hcy)
  change (∑ p, ∑ i, A p i * U p i) = 0
  have eq : (∑ p, ∑ i, A p i * U p i) =
      ∑ p, ∑ i, A p i * (U p t - U r t + U r i) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by rw [hU p i]
  rw [eq]
  simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,ha.1,zero_mul,
    zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ha.2,zero_mul,Finset.sum_const_zero]

def push (p : Fin (m+1)) (A : EdgeVec K m n) : EdgeVec K (m+1) n :=
  p.insertNth (α := fun _ => Fin n → K) 0 A

lemma push_cycle (p : Fin (m+1)) {A : EdgeVec K m n} (ha : cyclic A) :
    cyclic (push p A) := by
  constructor
  · intro i
    cases i using Fin.succAboveCases p with
    | p j => simpa [push] using ha.1 j
    | _ => simp [push]
  · intro j
    rw [Fin.sum_univ_succAbove _ p]
    simp [push,ha.2]

theorem orth_restrict (p : Fin (m+1)) {B : Pairing K (m+1) n} (ho : orthogonal B) :
    orthogonal (fun i u j v => B (p.succAbove i) u (p.succAbove j) v) := by
  intro A C ha hc
  have h := ho (push p A) (push p C) (push_cycle p ha) (push_cycle p hc)
  have inner (r : Fin (m+1)) (t : Fin n) :
      (∑ q, ∑ j, B r t q j * push p C q j) = ∑ q, ∑ j, B r t (p.succAbove q) j * C q j := by
    rw [Fin.sum_univ_succAbove _ p]
    simp [push]
  unfold bil at h
  simp_rw [inner] at h
  rw [Fin.sum_univ_succAbove _ p] at h
  simpa [push,bil] using h

abbrev binary (bit : Fin m → Fin n → Fin m → Fin n → Bool) : Pairing (ZMod 2) m n :=
  fun p i q j => if bit p i q j then 1 else 0

lemma weighted [CharP K 2] (D : Data K m n) (h : orthogonal (binary D.bit))
    (r : Fin m) (t : Fin n) : orthogonal D.matrix := by
  let inst := ZMod.algebra K 2
  have eq : D.matrix = fun p i q j => algebraMap (ZMod 2) K (binary D.bit p i q j) := by
    funext p i q j
    simp only [Data.matrix,binary]
    split <;> simp
  rw [eq]
  exact orth_extend K h r t

theorem binary_deletion [CharP K 2] [CharP E 2] (ha : 0 < a) (hd : 0 < d) (L : ℕ)
    (D : Data E (2*a+1) (2*d)) (p : Fin (2*a+1)) (S : Data K (2*a) (2*d))
    (emb : Data.Embedded (D.remove p) S)
    (ho : orthogonal (binary D.bit))
    {P : Pairing E (2*a+1) (2*d)} (hp : Path P)
    {Q : Pairing K (2*a) (2*d)} (hq : Path Q) :
    finrank E ((D.along P).space a d L 1) ≤ finrank K ((S.along Q).space a d L 0) := by
  let r : Fin (2*a) := ⟨0, by omega⟩
  let t : Fin (2*d) := ⟨0, by omega⟩
  apply Data.delete_any ha hd L D p S emb (weighted D ho p t) _ hp hq
  apply weighted S _ r t
  rw [← emb.bits]
  exact orth_restrict (B := binary D.bit) p ho

#print axioms orth_extend
#print axioms binary_deletion
end
end Harborth.EvenStage
