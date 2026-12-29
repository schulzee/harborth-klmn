import EvenStageNext

/-! Card 202. Halves on the enlarged support, before and after row
division. Products of two halves obey the ordinary and mixed caps. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

abbrev Pair (a d : ℕ) := Slot a d 1 × Slot a d 1
abbrev Half (K : Type) (a d : ℕ) := Pair a d → K
def good (t : Pair a d) :=
  t.1.1.val + t.2.1.val + 2 ≤ 2*d ∧ t.1.2.val + t.2.2.val + 2 ≤ 2*a ∧
  t.1.1.val + t.2.2.val + 3 ≤ a+d ∧ t.1.2.val + t.2.1.val + 3 ≤ a+d
def supported (A : Half K a d) := ∀ t, A t ≠ 0 → good t
def basis (t : Pair a d) : Func K := mono t.1.1 t.1.2 t.2.1 t.2.2
def part (A : Half K a d) : Func K := ∑ t, A t • basis t

def Represents (A : Half K a d) (W : Func K) :=
  supported A ∧ ∀ u s v y, W u s v y = part A u s v y + part A v y u s

lemma part_expand (A : Half K a d) (u s v y : K) :
    part A u s v y = ∑ t, A t * basis t u s v y := by
  simp [part,Finset.sum_apply]

lemma product_zero (L : Func K →ₗ[K] K) (G : Func K)
    {A : Half K a d} {W : Func K} (rep : Represents A W)
    (hz : ∀ f e g h, f+g+4 ≤ 4*d → e+h+4 ≤ 4*a →
      f+h+5 ≤ 2*d+2*a → e+g+5 ≤ 2*d+2*a →
      L (fun u s v y => G u s v y * mono f e g h u s v y) = 0) :
    L (fun u s v y => G u s v y * W u s v y * part A u s v y) = 0 := by
  let T (r t : Pair a d) : Func K :=
    fun u s v y => G u s v y * (basis r u s v y * basis t u s v y)
  have term (r t : Pair a d) (hr : good r) (ht : good t) : L (T r t) = 0 := by
    have eq : T r t = fun u s v y => G u s v y *
        mono (r.1.1.val+t.1.1.val) (r.1.2.val+t.1.2.val)
          (r.2.1.val+t.2.1.val) (r.2.2.val+t.2.2.val) u s v y := by
      funext u s v y; simp only [T,basis,mono,pow_add]; ring
    unfold good at hr ht
    rw [eq]
    exact hz _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have eq : (fun u s v y => G u s v y * W u s v y * part A u s v y) =
      ∑ r, ∑ t, (A r*A t) • (T r t + T r.swap t) := by
    funext u s v y
    rw [rep.2,part_expand,part_expand,← Finset.sum_add_distrib]
    simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply,T,basis,mono,Prod.swap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hr : A r = 0
  · simp [hr]
  by_cases ht : A t = 0
  · simp [ht]
  have g := rep.1 r hr
  have g' : good r.swap := by dsimp [good,Prod.swap]; unfold good at g; omega
  rw [map_smul,map_add,term r t g (rep.1 t ht),term r.swap t g' (rep.1 t ht),add_zero,smul_zero]

lemma defect_half (D : Data K (2*a) (2*d)) {R : Pairing K (2*a) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path R)
    {A : Half K a d} {W : Func K} (rep : Represents A W) :
    D.defect R (fun u s v y => y*(u+v)*W u s v y*part A u s v y) = 0 := by
  apply product_zero _ (fun u _ v y => y*(u+v)) rep
  intro f e g h h1 h2 h3 h4
  exact D.defect_product ho adj hp (by omega) (by omega) h3 h4

lemma plain_part {u : Fin (2*d) → K} (hu : Function.Injective u)
    {A : Half K a d} {W : Func K} (rep : Represents A W) (s : K) :
    plain u s (fun x b v y => v*W x b v y*part A x b v y) = 0 := by
  apply product_zero _ (fun _ _ v _ => v) rep
  intro f e g h h1 _ _ _
  have eq : (fun x b v y : K => v * mono f e g h x b v y) = mono f e (g+1) h := by
    funext x b v y; unfold mono; ring
  rw [eq,plain_mono u hu s (by omega)]

#print axioms defect_half
#print axioms plain_part
end
end Harborth.EvenStage.OrderOne

