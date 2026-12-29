import SevenColumnDefs
namespace Harborth.PoleCoefficients.Column
open Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
    (D : Data K (2*a+1) (2*d))
    (T : Fin (2*d) → Tournament (Fin (2*a+1)))
    (Q : Fin (2*d) → K → K → K) (W N : Func K)

omit [CharP K 2] in
lemma common_square (ord : Ordered D T) (quot : ∀ i s y, W (D.u i) s (D.u i) y = (s-y)*Q i s y)
    (half : Half W N) (prod : W*N ∈ Product a d) (j : Fin (2*d)) :
    (∑ p, ∑ q, lagrangeWeight D.x p * lagrangeWeight D.x q *
      D.matrix p j q j * (D.x p-D.x q) * W (D.u j) (D.x p) (D.u j) (D.x q) *
        N (D.u j) (D.x p) (D.u j) (D.x q)) =
      ∑ p, ∑ q, factor D.x p q * (liftedRow T D.x Q j p q)^2 := by
  let F := fun p q => lagrangeWeight D.x p * lagrangeWeight D.x q * D.x q *
    (W * N) (D.u j) (D.x p) (D.u j) (D.x q)
  have z (p) : F p p = 0 := by simp [F,quot j (D.x p) (D.x p)]
  have hz : ∑ p, ∑ q, F p q = 0 := unrestricted D prod _
  rw [← Balanced.split (T j) F z] at hz
  rw [eq_comm,← sub_eq_zero,← hz]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have e : (tourEntry (K:=K) ((T j).adj p q))^2 = tourEntry (K:=K) ((T j).adj p q) := by
    simp [tourEntry]
  by_cases h : p = q
  · subst q; simp [liftedRow,z]
  rw [ord j p q h]
  unfold liftedRow factor F
  simp only [Pi.mul_apply,lagWt_eq_lagrangeWeight,mul_pow,e]
  rw [mul_assoc (tourEntry (K:=K) ((T j).adj p q)) _ (_^2),← mul_pow,← quot j,
    half (D.u j) (D.x p) (D.u j) (D.x q),half (D.u j) (D.x q) (D.u j) (D.x p)]
  ring

omit [CharP K 2] in
lemma matrix_square (ord : Ordered D T) (quot : ∀ i s y, W (D.u i) s (D.u i) y = (s-y)*Q i s y)
    (half : Half W N) (prod : W*N ∈ Product a d)
    (cross : ZeroCross D W) :
    D.quad D.matrix (halfProduct W N) = rawS D.u D.x (liftedRow T D.x Q) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,halfProduct,rawS]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun j _ => ?_
  have eq := congrArg (fun x => factor D.u j j * x) (common_square D T Q W N ord quot half prod j)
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

theorem square_of_half (ord : Ordered D T) (quot : ∀ i s y, W (D.u i) s (D.u i) y = (s-y)*Q i s y)
    (half : Half W N) (prod : W*N ∈ Product a d)
    (cross : ZeroCross D W) {P : Pairing K (2*a+1) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j)
    (key : D.quad D.lift (halfKey W N) = 0) : rawS D.u D.x (liftedRow T D.x Q) = initialSquare D.u D.x (lifted D W) := by
  have hx : D.defect P (halfProduct W N) = 0 :=
    column_exchange D ho adj hp prod
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    ← hl,sub_eq_zero,← map_add] at hx
  have eq : halfProduct W N + EvenStage.flip (halfProduct W N) = squareTerm W - halfKey W N := by
    funext u s v y
    change halfProduct W N u s v y + halfProduct W N v y u s = _
    simp only [Pi.sub_apply,squareTerm,halfProduct,halfKey,half u s v y,half v y u s]
    rw [show y-s = s-y by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]]
    ring
  rw [eq,map_sub,key,sub_zero] at hx
  rw [← matrix_square D T Q W N ord quot half prod cross,hx,lift_square D W bin]

theorem trace_of_half (ind : D.JointIndependent)
    (half : Half W N) (prod : W*N ∈ Product a d)
    (cross : ZeroCross D W) {P : Pairing K (2*a+1) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j)
    (key : D.quad D.lift (halfKey W N) = 0) : D.ColumnTrace adj W := by
  intro R quot p q k l h₁ h₂ h₃ h₄
  have sq := square_of_half D (columnTour D adj) R W N (order_column D adj)
    quot half prod cross ho adj hp hl bin key
  obtain ⟨A,B⟩ := ind.axes k l p q
  rw [← rawZ_eq,initial_derivatives B A D.hu D.hx (by omega) (by omega)
    (by omega) (by omega) _ _ sq]
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,rawF,lifted,powerWeight,
    lagWt_eq_lagrangeWeight,← Finset.sum_add_distrib]
  symm
  rw [sum_comm_cycle]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms trace_of_half
end
end Harborth.PoleCoefficients.Column
