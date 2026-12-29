import TenColumnHalf
namespace Harborth.EvenStage.Ten
open Harborth.PoleCoefficients Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {W N : Func K}

lemma plain_prod (u : Fin 10 → K) (hu : Function.Injective u) (s : K)
    (prod : W*N ∈ Product 4 5) :
    plain u s (fun x b v y => v*W x b v y*N x b v y) = 0 := by
  let T := (plain u s).comp (LinearMap.mul K (Func K) (fun _ _ v _ => v))
  have le : Product (K:=K) 4 5 ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,e,g,h,a,_,_,_,rfl⟩
    have eq : (fun (_ _ : K) v (_ : K) => v)*mono f e g h = mono f e (g+1) h := by
      funext x b v y; simp only [Pi.mul_apply,mono,pow_succ]; ring
    simp only [SetLike.mem_coe,LinearMap.mem_ker,T,LinearMap.comp_apply,LinearMap.mul_apply',eq]
    exact plain_mono _ hu _ (by omega)
  simp only [mul_assoc]
  exact le prod

lemma exchange_prod (D : Data K 9 10) {P : Pairing K 9 10} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) (prod : W*N ∈ Product 4 5) :
    D.defect P (fun u s v y => y*(u+v)*W u s v y*N u s v y) = 0 := by
  let T := (D.defect P).comp (LinearMap.mul K (Func K) (fun u _ v y => y*(u+v)))
  have le : Product (K:=K) 4 5 ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,e,g,h,a,b,c,d,rfl⟩
    exact D.defect_product ho adj hp (by omega) (by omega) (by omega) (by omega)
  simp_rw [mul_assoc (_ * _) (W _ _ _ _) (N _ _ _ _)]
  exact le prod

variable [CharP K 2]
lemma ordered_row (u : Fin 10 → K) (hu : Function.Injective u) (s : K)
    (half : Half W N) (prod : W*N ∈ Product 4 5) (B : Fin 10 → Fin 10 → K)
    (adj : ∀ i j, i ≠ j → B i j + B j i = 1) :
    (∑ i, ∑ j, lagWt u i * lagWt u j * B i j *
      ((u i + u j) * W (u i) s (u j) s * N (u i) s (u j) s)) =
    ∑ i, ∑ j, factor u i j * B i j * W (u i) s (u j) s ^ 2 := by
  let V (i j) := u j * W (u i) s (u j) s * N (u i) s (u j) s
  let C (i j) := lagWt u i * lagWt u j * B i j
  apply sub_eq_zero.mp
  rw [char2_sub_eq_add]
  trans (∑ i, ∑ j, C i j * V i j) + (∑ i, ∑ j, C i j * V j i)
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold C V factor
    rw [half (u i) s (u j) s,half (u j) s (u i) s,CharTwo.add_sq]
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2,add_comm,add_assoc,add_left_comm]
  rw [Finset.sum_comm (f := fun i j => C i j * V j i)]
  trans plain u s (fun x b v y => v * W x b v y * N x b v y)
  · simp only [plain,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp [V,half (u i) s (u i) s,char2_add_self]
    have h : C i j + C j i = lagWt u i * lagWt u j := by
      unfold C
      rw [mul_comm (lagWt u j) (lagWt u i),← mul_add,adj i j e,mul_one]
    rw [← add_mul,h]
  exact plain_prod u hu s prod

theorem row_square (D : Data K 9 10) (adj : Adjacency D.matrix)
    (half : Half W N) (prod : W*N ∈ Product 4 5) (hc : ZeroCross (a:=4) (d:=5) D W) :
    D.quad D.matrix (fun u s v y => y*(u+v)*W u s v y*N u s v y) = rawS D.x D.u (D.traceRows W) := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,rawS]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · have h := ordered_row D.u D.hu (D.x p) half prod (fun i j => D.matrix p i p j)
      (fun i j ne => by simpa [ne,char2_sub_eq_add] using adj p i p j)
    refine Eq.trans ?_ ((congrArg (factor D.x p p * ·) h).trans ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      simp only [factor,lagWt_eq_lagrangeWeight]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Data.traceRows,Finset.mul_sum,mul_pow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have sq : D.matrix p i p j ^ 2 = D.matrix p i p j := by
        unfold Data.matrix; split <;> simp
      rw [sq]; ring
  · intro q _ ne
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases e : i = j
    · simp [e,char2_add_self]
    by_cases b : D.bit p i q j
    · simp [hc p i q j ne.symm e b]
    · simp [Data.matrix,b]
end
end Harborth.EvenStage.Ten
