import SpokeAlternationOdd
import SpokeAlternationPath

/-! Two applications of the triangular coefficient detector. -/
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
def extendTri (n : ℕ) (f : Tri K m) : Tri K n :=
  fun i j => if h : i.val < m ∧ j.val < m then f ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0

lemma ext_sym {f : Tri K m} (sym : Tri.Sym f) : Tri.Sym (extendTri n f) := by
  intro i j
  unfold extendTri
  split <;> split
  · exact sym _ _
  · omega
  · omega
  · rfl

lemma ext_bound {f : Tri K m} (cap : ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n) :
    Tri.Bound (extendTri n f) := by
  intro i j ne
  unfold extendTri at ne
  split at ne
  · exact cap _ _ ne
  · contradiction

lemma ext_apply (le : m ≤ n) (f : Tri K m) (i j : Fin m) :
    extendTri n f (Fin.castLE le i) (Fin.castLE le j) = f i j := by
  simp [extendTri]

lemma ext_value (le : m ≤ n) (f : Tri K m) (s y : K) :
    Tri.value (extendTri n f) s y = Tri.value f s y := by
  symm
  unfold Tri.value
  have inj : Function.Injective (Fin.castLE le) := Fin.castLE_injective le
  apply Fintype.sum_of_injective _ inj
  · intro i out
    have hi : ¬ i.val < m := fun h => out ⟨⟨i.val,h⟩,rfl⟩
    simp [extendTri,hi]
  intro i
  apply Fintype.sum_of_injective _ inj
  · intro j out
    have hj : ¬ j.val < m := fun h => out ⟨⟨j.val,h⟩,rfl⟩
    simp [extendTri,hj]
  intro j
  rw [ext_apply]
  rfl

def traceCol (J : Box K m n) (u : K) : Tri K n :=
  fun e h => ∑ f, ∑ g, J f g e h * u^f.val * u^g.val

lemma trace_val (J : Box K m n) (u s y : K) :
    Tri.value (traceCol J u) s y = val J u s u y := by
  simp only [Tri.value,traceCol,val,sum_mul]
  rw [Tri.interchange]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun h _ => ?_
  ring

lemma trace_sym {J : Box K m n} (sym : Symm J) (u : K) : Tri.Sym (traceCol J u) := by
  intro e h
  unfold traceCol
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [sym g f e h]
  ring

variable [CharP K 2] {J : Box K (d+L) (a+L)}
  (E : EvenStage.Data K (2*a+1) (2*d)) (P : Pairing K (2*a+1) (2*d))

lemma trace_zero (ha : L ≤ a) (hp : Path P) (ho : orthogonal E.matrix)
    (adj : Adjacency E.matrix) (ind : Tri.Independent E.x)
    (sym : Symm J) (cap : Support a d L J) (cross : CrossJ E J)
    (tests : Keys.Tests (E.along P) L (fun u s v y => (u+v)*(s+y)*val J u s v y))
    (i : Fin (2*d)) (e : Fin (a+L)) : traceCol J (E.u i) e e = 0 := by
  have le : a+L ≤ 2*a+1 := by omega
  let T := E.transpose.tournaments (trans_adj E adj) i
  have sy := ext_sym (n:=2*a+1) (trace_sym sym (E.u i))
  have bd : Tri.Bound (extendTri (2*a+1) (traceCol J (E.u i))) := by
    apply ext_bound
    intro b c ne
    by_contra bad
    apply ne
    refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => ?_
    have h : J f g b c = 0 := by
      by_contra z
      have h := (cap _ _ _ _ z).1
      unfold caps at h
      omega
    rw [h,zero_mul,zero_mul]
  rw [← ext_apply le (traceCol J (E.u i)) e e]
  apply Tri.diagonal_coeff E.hx sy T
  apply odd_alternating E.hx ind sy bd T
  intro k hk
  have eq : Tri.value (extendTri (2*a+1) (traceCol J (E.u i))) =
      fun s y => val J (E.u i) s (E.u i) y := by
    funext s y; rw [ext_value le,trace_val]
  rw [eq]
  exact response_zero E P hp ho adj sym cap cross tests i k hk

theorem fixed_zero (ha : L ≤ a) (hd : L ≤ d) (pd : 0 < d)
    (hp : Path P) (ho : orthogonal E.matrix) (adj : Adjacency E.matrix) (ind : Tri.Independent E.x)
    (sym : Symm J) (cap : Support a d L J) (cross : CrossJ E J)
    (tests : Keys.Tests (E.along P) L (fun u s v y => (u+v)*(s+y)*val J u s v y))
    (f : Fin (d+L)) (e : Fin (a+L)) : J f f e e = 0 := by
  let B : Tri K (d+L) := fun i j => J i j e e
  have le : d+L ≤ 2*d := by omega
  have sy : Tri.Sym B := fun i j => sym i j e e
  have bd : Tri.Bound (extendTri (2*d) B) := by
    apply ext_bound
    intro i j ne
    have h := (cap i j e e ne).1
    unfold caps at h
    omega
  change B f f = 0
  rw [← ext_apply le B f f]
  apply Tri.diagonal_coeff E.hu (ext_sym sy) (E.tournaments adj 0)
  apply Tri.diagonal_polynomial E.hu (by omega) bd
  intro i
  rw [ext_value le]
  exact trace_zero E P ha hp ho adj ind sym cap cross tests i e

#print axioms fixed_zero
end
end Harborth.BasePaper.Spoke.Extract
