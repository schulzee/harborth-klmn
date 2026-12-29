import ResidueDoubleGradient
namespace Harborth.ResidueDouble
open Polynomial
noncomputable section
variable {K : Type} [Field K] [Infinite K] [CharP K 2] {a b c : ℕ}
  {F : Tensor K} {D : Labels K a b c}

abbrev Tri (K : Type) := K → K → K → K
def res (F : Tensor K) (x y z : K) := F (line z x) (line z y)
def W (D : Labels K a b c) (z : K) := ∏ k, (z + D.w k)

structure Slice (a b : ℕ) (S : Tri K) : Prop where
  symm : ∀ x y z, S x y z = S y x z
  deg : ∀ x z, Deg (a+b-2) (fun y => S x y z)
  small : a+b < 2 → ∀ x y z, S x y z = 0

structure Shape (a b : ℕ) (S : Tri K)  : Prop extends Slice a b S where
  last : ∀ x y, Deg (2*a) (S x y)

theorem slice_exists (h : Caps a b c F) (e : Adj D F) :
    ∃ G : Tri K, Slice a b G ∧ ∀ x y z, res F x y z = (x+y)^2 * G x y z := by
  have aux (x z : K) := (h.C (line z x) z).double x (h.zero _) (double_zero h e x z)
  choose g hd hs he using aux
  let G : Tri K := fun x y z => g x z y
  have eq (x y z : K) : res F x y z = (x+y)^2 * G x y z := by
    simpa only [res,G,CharTwo.sub_eq_add,add_comm y x] using he x z y
  refine ⟨G,⟨?_,hd,fun h' x y z => hs x z h' y⟩,eq⟩
  intro x y z
  by_cases hx : x = y
  · rw [hx]
  have nz : x+y ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hx
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  rw [← eq,add_comm x y,← eq]
  exact h.symm _ _

omit [Infinite K] in
theorem W_deg (D : Labels K a b c) : Deg (2*c) (W D) :=
  ⟨Lagrange.nodal Finset.univ D.w,by simp [Lagrange.natDegree_nodal],
    fun z => by simp [Lagrange.eval_nodal,W,CharTwo.sub_eq_add]⟩

omit [Infinite K] in
theorem W_node (D : Labels K a b c) (k) : W D (D.w k) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) (CharTwo.add_self_eq_zero _)

omit [Infinite K] in
theorem W_nonzero (D : Labels K a b c) {z : K} (hz : z ∉ Set.range D.w) : W D z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr (fun e => hz ⟨k,e.symm⟩)

omit [CharP K 2] in
theorem res_deg (h : Caps a b c F) (x y : K) :
    Deg (a+c+(a+c)) (res F x y) := by
  apply Deg.diag (F:=fun z w => F (line z x) (line w y))
  · intro w
    refine ((h.B (line w y) x).shift x).eq ?_
    intro z
    rw [h.symm]
    simp only [line,col, add_comm z x]
  · intro z
    refine ((h.B (line z x) y).shift y).eq ?_
    intro w
    simp only [line,col, add_comm w y]

omit [Infinite K] [CharP K 2] in
lemma Deg.sub {n : ℕ} {f g : K → K} (hf : Deg n f) (hg : Deg n g) :
    Deg n (fun t => f t - g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,i⟩ := hg
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),fun t => by rw [eval_sub,h,i]⟩

theorem factor (h : Caps a b c F) (e : Adj D F) :
    ∃ S : Tri K, Shape a b S ∧ ∀ x y z, res F x y z = W D z * (x+y)^2 * S x y z := by
  obtain ⟨G,hg,eg⟩ := slice_exists h e
  obtain ⟨v,hv,ne⟩ := samples (2*a) (Set.range D.w) (Set.finite_range _)
  let l := Lagrange.basis Finset.univ v
  let S : Tri K := fun x y z => ∑ i, (l i).eval z * ((W D (v i))⁻¹ * G x y (v i))
  have sh : Shape a b S := by
    constructor
    · constructor
      · intro x y z; simp only [S,hg.symm x y]
      · intro x z
        exact Deg.sum (F:=fun i y => (l i).eval z * ((W D (v i))⁻¹ * G x y (v i)))
          (fun i => ((hg.deg x (v i)).scale _).scale _)
      · intro hn x y z; simp [S,hg.small hn]
    · intro x y
      refine Deg.eq (Deg.sum (F:=fun i z => ((W D (v i))⁻¹ * G x y (v i)) * (l i).eval z)
        (fun i => Deg.scale _ ⟨l i,?_,fun _ => rfl⟩)) ?_
      · simp [l,Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i)]
      · intro z; simp only [S,mul_comm]
  refine ⟨S,sh,?_⟩
  intro x y z
  have hd : Deg (a+c+(a+c)) (fun r => W D r * (x+y)^2 * S x y r) := by
    rw [show a+c+(a+c) = 2*c+2*a by omega]
    exact (((W_deg D).scale ((x+y)^2)).mul (sh.last x y)).eq (by intro t; rw [mul_comm ((x+y)^2)])
  have hi : Function.Injective (nodes D.w v 0) := inj D.wi hv (by
    intro k i eq; exact ne i ⟨k,eq.trans (add_zero _)⟩)
  apply sub_eq_zero.mp
  refine ((res_deg h x y).sub hd).zero hi (by simp; omega) ?_ z
  rintro (k|i)
  · change res F x y (D.w k) - W D (D.w k) * _ * _ = 0
    rw [W_node,zero_mul,zero_mul,sub_zero]
    exact starC h e k x y
  · simp only [nodes,Sum.elim_inr,add_zero]
    have val : S x y (v i) = (W D (v i))⁻¹ * G x y (v i) := by
      unfold S
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [show (l i).eval (v i) = 1 from Lagrange.eval_basis_self hv.injOn (Finset.mem_univ _),one_mul]
      · intro j hj hne
        rw [show (l j).eval (v i) = 0 from Lagrange.eval_basis_of_ne hne (Finset.mem_univ _),zero_mul]
    rw [val,eg]
    have hw := W_nonzero D (ne i)
    field_simp
    ring

#print axioms factor
end
end Harborth.ResidueDouble
