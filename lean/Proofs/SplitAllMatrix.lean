import SplitAllScale
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid Harborth.SplitAll
open OddTwo.Star OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {a b p n m N M : ℕ} {J : Array4 K m n} {h : I m}

abbrev Rect (a b : ℕ) := I a × I b

def bracket (x : Fin M → K) (T : Fin N → Fin M → Fin M → K)
    (z : Fin N) (r : Rect b a) (s : Rect a b) :=
  localTest x (T z) (fun u v => u ^ s.1.val * v ^ s.2.val) r.1.val r.2.val

def poly (z : ℕ → Rect a b → K) (p : ℕ) (u y v : K) :=
  ∑ j ∈ range (p+1), ∑ s, z j s * u ^ s.1.val * v ^ s.2.val * y^j

lemma poly_face (cap : FaceCap J h a p b) : ∃ z : ℕ → Rect a b → K, face J h = poly z p := by
  let P := fun j : ℕ => fun s v : K => if h' : j < m+1 then
    ∑ k, ∑ l, J h ⟨j,h'⟩ k l * s^k.val * v^l.val else 0
  have rep (j : ℕ) : Rep a b (P j) := by
    by_cases e : j < m+1
    · simp only [P,dif_pos e]
      apply Rep.sum; intro k
      apply Rep.sum; intro l
      by_cases f : J h ⟨j,e⟩ k l = 0
      · simp only [f,zero_mul]; exact Rep.zero
      exact Rep.mono _ _ _ (cap _ _ _ f).1 (cap _ _ _ f).2.2
    simp only [P,dif_neg e]; exact Rep.zero
  choose f hf using rep
  refine ⟨fun j s => f j s.1 s.2,?_⟩
  funext u y v
  have eq : face J h u y v = ∑ j ∈ range (m+1), P j u v * y^j := by
    rw [face_sum,← Fin.sum_univ_eq_sum_range (fun j => P j u v * y^j),sum_comm_cycle]
    simp only [P,dif_pos (Fin.isLt _),Fin.eta,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have cut (j : ℕ) (hj : p < j ∨ m < j) : P j u v * y^j = 0 := by
    unfold P
    split
    next e =>
      rw [sum_eq_zero,zero_mul]
      refine fun k _ => sum_eq_zero fun l _ => ?_
      have z : J h ⟨j,e⟩ k l = 0 := by
        by_contra nz; have t := (cap _ _ _ nz).2.1; simp only at t;omega
      rw [z,zero_mul,zero_mul]
    exact zero_mul _
  have same : (∑ j ∈ range (m+1), P j u v * y^j) = ∑ j ∈ range (p+1), P j u v * y^j := by
    rcases le_total m p with e|e
    · exact sum_subset (range_mono (by omega)) (fun j _ out => cut j (by simp only [mem_range] at out;omega))
    exact (sum_subset (range_mono (by omega)) (fun j _ out => cut j (by simp only [mem_range] at out;omega))).symm
  rw [eq,same]
  simp only [poly,hf,evalBiv,Fintype.sum_prod_type,sum_mul]

lemma poly_test (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (z : ℕ → Rect a b → K) (i : Fin N) (v : Rect b a) :
    localTest x (T i) (fun s w => poly z p s (y i) w) v.1.val v.2.val =
      output (bracket x T) y p z i v := by
  simp only [output,bracket,localTest,tested,poly,sum_mul,mul_sum]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem injective (x : Fin M → K) (y : Fin N → K) (T : Fin N → Fin M → Fin M → K)
    (full : MomentRank y (bracket (a:=a) (b:=b) x T) p) (bound : p+2 ≤ N)
    (cap : FaceCap J h a p b) (test : Tests x y a b p T (face J h)) : face J h = 0 := by
  obtain ⟨z,eq⟩ := poly_face cap
  rw [eq] at test ⊢
  have zero : ∀ j < p+1, ∀ u, z j u = 0 := by
    apply full
    intro v l hl
    simp_rw [← poly_test]
    exact test _ _ _ (Nat.le_of_lt_succ v.1.isLt) (Nat.le_of_lt_succ v.2.isLt) (by omega)
  funext s y v
  exact sum_eq_zero fun j hj => sum_eq_zero fun u _ => by rw [zero _ (mem_range.mp hj),zero_mul,zero_mul,zero_mul]

#print axioms injective
end
end Harborth.EvenStage.Cluster
