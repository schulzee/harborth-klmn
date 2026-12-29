import PoleCoefficientsRoom
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1)))
    (Q : Fin (2*d) → BivPoly K (a-1) (a-1)) (W N : Func K)

def Ordered : Prop := ∀ i p q, p ≠ q →
  D.matrix p i q i = tourEntry (K:=K) ((T i).adj p q)

def ZeroCross : Prop := ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
  W (D.u i) (D.x p) (D.u j) (D.x q) = 0

def Quotient : Prop := ∀ i s y, W (D.u i) s (D.u i) y = (s-y)*evalBiv (Q i) s y

def Half : Prop := ∀ u s v y, W u s v y = N u s v y + N v y u s

def halfProduct : Func K := fun u s v y => v*(s-y)*(W u s v y*N u s v y)
def halfKey : Func K := fun u s v y => (u-v)*(s-y)*W u s v y*N u s v y
def squareTerm : Func K := fun u s v y => u*(s-y)*W u s v y^2

omit [CharP K 2] in
lemma common_square (ord : Ordered D T) (quot : Quotient D Q W)
    (half : Half W N) (hw : W ∈ Room a d i) (hn : N ∈ Room a d i) (j : Fin (2*d)) :
    (∑ p, ∑ q, lagrangeWeight D.x p * lagrangeWeight D.x q *
      D.matrix p j q j * (D.x p-D.x q) * W (D.u j) (D.x p) (D.u j) (D.x q) *
        N (D.u j) (D.x p) (D.u j) (D.x q)) =
      ∑ p, ∑ q, factor D.x p q * (common D T Q j p q)^2 := by
  let F := fun p q => lagrangeWeight D.x p * lagrangeWeight D.x q * D.x q *
    (W * N) (D.u j) (D.x p) (D.u j) (D.x q)
  have z (p) : F p p = 0 := by simp [F,quot j (D.x p) (D.x p)]
  have hz : ∑ p, ∑ q, F p q = 0 := unrestricted D (product_room hw hn) _
  rw [← Balanced.split (T j) F z] at hz
  rw [eq_comm,← sub_eq_zero,← hz]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have e : (tourEntry (K:=K) ((T j).adj p q))^2 = tourEntry (K:=K) ((T j).adj p q) := by
    simp [tourEntry]
  by_cases h : p = q
  · subst q; simp [common,z]
  rw [ord j p q h]
  unfold common factor F
  simp only [Pi.mul_apply,lagWt_eq_lagrangeWeight,mul_pow,e]
  rw [mul_assoc (tourEntry (K:=K) ((T j).adj p q)) _ (_^2),← mul_pow,← quot j,
    half (D.u j) (D.x p) (D.u j) (D.x q),half (D.u j) (D.x q) (D.u j) (D.x p)]
  ring

omit [CharP K 2] in
lemma matrix_square (ord : Ordered D T) (quot : Quotient D Q W)
    (half : Half W N) (hw : W ∈ Room a d i) (hn : N ∈ Room a d i)
    (cross : ZeroCross D W) :
    D.quad D.matrix (halfProduct W N) = rawS D.u D.x (common D T Q) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,halfProduct,rawS]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun j _ => ?_
  have eq := congrArg (fun x => factor D.u j j * x) (common_square D T Q W N ord quot half hw hn j)
  simp only [Finset.mul_sum,mul_assoc] at eq
  simp only [mul_assoc]
  rw [← eq]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · unfold factor
    rw [lagWt_eq_lagrangeWeight]; ring
  intro k _ hk
  by_cases h : p = q
  · simp [h]
  by_cases b : D.bit p j q k = true
  · simp [cross p j q k h hk.symm b]
  simp [Data.matrix,b]

lemma lift_square (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    D.quad D.lift (squareTerm W) = initialSquare D.u D.x (lifted D W) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,initialSquare,lifted,factor,mul_pow,bin,
    lagWt_eq_lagrangeWeight,squareTerm,CharTwo.sub_eq_add]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem square_of_half (ord : Ordered D T) (quot : Quotient D Q W)
    (half : Half W N) (hw : W ∈ Room a d i) (hn : N ∈ Room a d i)
    (cross : ZeroCross D W) {P : Pairing K (2*a+1) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j)
    (key : D.quad D.lift (halfKey W N) = 0) : Square D T Q W := by
  have hx : D.defect P (halfProduct W N) = 0 :=
    column_exchange D ho adj hp (product_room hw hn)
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    ← hl,sub_eq_zero,← map_add] at hx
  have eq : halfProduct W N + EvenStage.flip (halfProduct W N) = squareTerm W - halfKey W N := by
    funext u s v y
    change halfProduct W N u s v y + halfProduct W N v y u s = _
    simp only [Pi.sub_apply,squareTerm,halfProduct,halfKey,half u s v y,half v y u s]
    rw [show y-s = s-y by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
    ring
  rw [eq,map_sub,key,sub_zero] at hx
  unfold Square
  rw [← matrix_square D T Q W N ord quot half hw hn cross,hx,lift_square D W bin]

#print axioms square_of_half
end
end Harborth.PoleCoefficients
