import SplitAllCover
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid Harborth.SplitAll
open OddTwo.Star OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {a b R p n m N M : ℕ} {J : Array4 K m n} {h : I m}

namespace Wide

def bracket (x : Fin M → K) (T : Fin N → Fin M → Fin M → K)
    (z : Fin N) (r : Rect b R) (s : Rect a b) :=
  localTest x (T z) (fun u v => u ^ s.1.val * v ^ s.2.val) r.1.val r.2.val

lemma poly_test (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (z : ℕ → Rect a b → K) (i : Fin N) (v : Rect b R) :
    localTest x (T i) (fun s w => poly z p s (y i) w) v.1.val v.2.val =
      output (bracket x T) y p z i v := by
  simp only [output,bracket,localTest,tested,poly,sum_mul,mul_sum]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem injective (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (full : MomentRank y (bracket (a:=a) (b:=b) (R:=R) x T) p) (bound : p+2 ≤ N)
    (cap : FaceCap J h a p b) (test : Tests x y R b p T (face J h)) : face J h = 0 := by
  obtain ⟨z,eq⟩ := poly_face cap
  rw [eq] at test ⊢
  have zero : ∀ j < p+1, ∀ u, z j u = 0 := by
    apply full
    intro v l hl
    simp_rw [← poly_test]
    exact test _ _ _ (Nat.le_of_lt_succ v.1.isLt) (Nat.le_of_lt_succ v.2.isLt) (by omega)
  funext s y v
  exact sum_eq_zero fun j hj => sum_eq_zero fun u _ => by rw [zero _ (mem_range.mp hj),zero_mul,zero_mul,zero_mul]


variable {α : ℕ} {D : Data K N M} {x : Fin M → K} {y : Fin N → K}

def Pass (D : Data K N M) (r : Fin N) (A p b α R : ℕ) : Prop :=
  ∀ {m n : ℕ} {J : Array4 K m n} {h : I m}, h.val = α → BundleAll.Peak J h →
    FaceCap J h A p b → BundleAll.Crossing D J →
    Tests D.u D.x R b p (fun z i j => D.matrix r i z j) (face J h) → False

lemma bracket_scale (ind : Independent x y) (S : Finset (Fin N))
    {T : Fin N → Fin M → Fin M → K} (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1) :
    Scale y (augmented (bracket (a:=a) (b:=b) (R:=R) x T)) S := by
  obtain ⟨φ,h,k⟩ := ind.2 S
  refine ⟨φ,?_,k⟩
  intro z v s
  cases s with
  | inl w =>
    have e (i j) : φ (T z i j) = base (T z i j) := by
      rcases bit z i j with t|t <;> simp [t]
    simp only [augmented,Sum.elim_inl,bracket,localTest,tested,lagrangeWeight,map_sum,
      map_prod,map_mul,map_pow,map_inv₀,map_sub,map_add,h,e]
  | inr w => simp only [augmented,Sum.elim_inr];split <;> simp

def Cover (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (a p b R : ℕ) : Prop :=
  ∃ (s : ℕ) (S : Fin s → Finset (Fin N)) (r : Fin s → ℕ),
    Set.PairwiseDisjoint Set.univ S ∧ p+1 ≤ ∑ i, r i ∧
    ∀ i, Rate y (augmented (bracket (a:=a) (b:=b) (R:=R) x T)) (S i) (r i)

theorem cover_iff (ind : Independent x y) (hy : Function.Injective y)
    (bound : p+2 ≤ N) {T : Fin N → Fin M → Fin M → K}
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1) :
    Cover x y T a p b R ↔ MomentRank y (bracket (a:=a) (b:=b) (R:=R) x T) p := by
  rw [← full_iff hy bound]
  constructor
  · rintro ⟨s,S,r,hdis,hq,hr⟩
    have all := disjoint_rates univ S r ind.1
      (fun i _ => bracket_scale (a:=a) (b:=b) (R:=R) ind (S i) bit)
      (by simpa using hdis) (fun i _ => hr i)
    exact all.mono (subset_univ _) hq
  intro h
  exact ⟨1,fun _ => univ,fun _ => p+1,by intro i _ j _ ne; exact (ne (Subsingleton.elim _ _)).elim,
    by simp,fun _ => h⟩

theorem covered [Infinite K] {r : Fin N} (ind : Independent D.u D.x)
    (bound : p+2 ≤ N) {T : Fin N → Fin M → Fin M → K}
    (bit : ∀ z i j, T z i j = 0 ∨ T z i j = 1)
    (free : FreeEdits D r a p b α T) (cover : Cover D.u D.x T a p b R) :
    Pass D r a p b α R := by
  intro m n J h eq top cap cross tests
  apply face_ne top
  apply injective D.u D.x T ((cover_iff ind D.hx bound bit).mp cover) bound cap
  intro k l t hk hl ht
  rw [← tests k l t hk hl ht]
  refine sum_congr rfl fun z _ => congrArg (lagrangeWeight D.x z * D.x z^t * ·) ?_
  unfold localTest
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : T z i j = D.matrix r i z j
  · rw [e]
  simp [tested,free eq top cap cross z i j e]


#print axioms covered
end Wide
end
end Harborth.EvenStage.Cluster
