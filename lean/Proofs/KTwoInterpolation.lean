import KTwoDefs

/-! K2mn, Lemma 3.1. Use the tensor product of four Lagrange bases.
Index zero denotes the distinguished node on each axis. A coefficient
on the product of the two boundary crosses must vanish by Two.slices. -/
namespace Harborth.Two.Interpolation
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

def lag {d : ℕ} (w : Fin (d+1) → K) (i : Fin (d+1)) : K[X] :=
  lagrangeWeight w i • nodal w i

private lemma lag_deg {d : ℕ} (w : Fin (d+1) → K) (i : Fin (d+1)) :
    (lag w i).natDegree ≤ d := by
  apply (natDegree_smul_le _ _).trans
  simp [nodal_natDegree]

lemma lag_node {d : ℕ} {w : Fin (d+1) → K} (hw : Function.Injective w)
    (i j : Fin (d+1)) : (lag w i).eval (w j) = if j = i then 1 else 0 := by
  rw [lag, eval_smul, smul_eq_mul]
  exact lagrangeWeight_mul_nodal_eval hw i j

private lemma eval_expand {d : ℕ} {p : K[X]} (h : p.natDegree ≤ d) (z : K) :
    p.eval z = ∑ i : Fin (d+1), p.coeff i * z ^ (i : ℕ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * z ^ i) _).symm

private def tensor (n : ℕ) (A B U V : K[X]) : T K n :=
  fun i j => (U.coeff i * V.coeff j) • (C A * B.map C)

private lemma tensor_bounded (A B U V : K[X]) (ha : A.natDegree ≤ m/2)
    (hb : B.natDegree ≤ (m-1)/2) : Bounded m (tensor n A B U V) := by
  intro i j
  constructor
  · exact (natDegree_smul_le _ _).trans ((natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans hb))
  · intro k
    rw [tensor, coeff_smul, coeff_C_mul, coeff_map]
    exact (natDegree_smul_le _ _).trans ((natDegree_mul_C_le _ _).trans ha)

private lemma tensor_eval (A B U V : K[X]) (hu : U.natDegree ≤ n/2)
    (hv : V.natDegree ≤ (n-1)/2) (x u y v : K) :
    value (tensor n A B U V) x u y v = A.eval x * B.eval y * U.eval u * V.eval v := by
  have hmap : (B.map C).eval (C y) = C (B.eval y) := by
    rw [eval_map, eval₂_at_apply]
  simp only [value, atXY, evalBiv, tensor, eval_smul, eval_mul, eval_C, hmap, smul_eq_mul]
  rw [eval_expand hu, Finset.mul_sum, Finset.sum_mul, eval_expand hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def valLin (n : ℕ) (x u y v : K) : T K n →ₗ[K] K where
  toFun p := value p x u y v
  map_add' p q := by
    simp only [value, atXY, evalBiv, Pi.add_apply, eval_add, add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [value, atXY, evalBiv, Pi.smul_apply, eval_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

omit [Field K] in
lemma subnodes {d M : ℕ} (h : d + 1 ≤ M) (x : Fin M → K)
    (hx : Function.Injective x) (i : Fin M) :
    ∃ w : Fin (d+1) → K, Function.Injective w ∧ w 0 = x i := by
  let f := Fin.castLE h
  let g := Equiv.swap (f 0) i
  exact ⟨x ∘ g ∘ f, hx.comp (g.injective.comp (Fin.castLE_injective h)),
    congrArg x (Equiv.swap_apply_left _ _)⟩


theorem interpolate (S : Submodule K (Grid m × Grid n → K))
    {a : Fin (m/2+1) → K} {b : Fin ((m-1)/2+1) → K}
    {c : Fin (n/2+1) → K} {d : Fin ((n-1)/2+1) → K}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hd : Function.Injective d) :
    ∃ F : S →ₗ[K] T K n, Function.Injective F ∧
      (∀ p, Bounded m (F p)) ∧
      (∀ p (z : Grid m × Grid n), value (F p) (a z.1.1) (c z.2.1) (b z.1.2) (d z.2.2) = p.val z) ∧
      ∀ p x u y v, value (F p) x u y v =
        ∑ z : Grid m × Grid n, p.val z * ((lag a z.1.1).eval x * (lag b z.1.2).eval y *
          (lag c z.2.1).eval u * (lag d z.2.2).eval v) := by
  let basis : Grid m × Grid n → T K n := fun z =>
    tensor n (lag a z.1.1) (lag b z.1.2) (lag c z.2.1) (lag d z.2.2)
  let F : S →ₗ[K] T K n := {
    toFun := fun p => ∑ z, p.val z • basis z
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have expand (p : S) (x u y v : K) :
      value (F p) x u y v =
      ∑ z : Grid m × Grid n, p.val z * ((lag a z.1.1).eval x * (lag b z.1.2).eval y *
         (lag c z.2.1).eval u * (lag d z.2.2).eval v) := by
    change valLin n x u y v (∑ z, p.val z • basis z) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (p.val z * ·) (tensor_eval _ _ _ _ (lag_deg c _) (lag_deg d _) x u y v)
  have recover (p : S) (z : Grid m × Grid n) :
      value (F p) (a z.1.1) (c z.2.1) (b z.1.2) (d z.2.2) = p.val z := by
    rw [expand, Finset.sum_eq_single z]
    · simp [lag_node ha, lag_node hb, lag_node hc, lag_node hd]
    · intro w _ h
      simp only [lag_node ha, lag_node hb, lag_node hc, lag_node hd]
      split_ifs <;> try simp only [mul_zero, zero_mul]
      exact False.elim (h (Prod.ext (Prod.ext (by symm; assumption) (by symm; assumption))
        (Prod.ext (by symm; assumption) (by symm; assumption))))
    · simp
  refine ⟨F, ?_, ?_, recover, expand⟩
  · intro p q h
    apply Subtype.ext
    funext z
    rw [← recover p z, ← recover q z, h]
  · intro p i j
    change Box _ _ ((∑ z, p.val z • basis z : T K n) i j)
    simp only [Finset.sum_apply, Pi.smul_apply]
    have bnd (z) : Box (m/2) ((m-1)/2) (basis z i j) :=
      tensor_bounded _ _ _ _ (lag_deg a _) (lag_deg b _) i j
    constructor
    · exact natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (natDegree_smul_le _ _).trans (bnd z).1
    · intro k
      rw [finsetSum_coeff]
      apply natDegree_sum_le_of_forall_le
      intro z _
      rw [coeff_smul]
      exact (natDegree_smul_le _ _).trans ((bnd z).2 k)

#print axioms interpolate
end
end Harborth.Two.Interpolation
