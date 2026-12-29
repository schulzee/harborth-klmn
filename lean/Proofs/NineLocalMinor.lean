import NineLocalDefs
import NineLocalWeights
import ParallelSmallOddSeries

namespace Harborth.EvenStage.Nine.Limit
open Harborth.Paper1 Harborth.OrderFree.Collision Finset
noncomputable section
variable {K ι : Type} [Field K] {O : Finset Ix} {q : ℕ}
set_option maxHeartbeats 1400000

abbrev Target (O : Finset Ix) := {i : Ix // i ∉ O}
abbrev Probe (ι : Type) (O : Finset Ix) := ι × Fin 2 × Target O × Target O × Target O

def out (x w : Ix → K) (M : Mask) (δ : ℕ) (Q : Fin q → K) (r : Fin 2) (j : Ix) :=
  ∑ i, w i * x i ^ (δ+r.val) * (x i + x j) * (∑ e, Q e * x i ^ e.val) * (M i j).toNat

def test (x w : Ix → K) (M : ι → Mask) (δ : ℕ) (Q : Fin q → K) (p : Probe ι O) :=
  let (k,r,i,j,l) := p
  let F := out x w (M k) δ Q r
  (x i - x j) * (F l - F j) - (x l - x j) * (F i - F j)

def linear (x w : Ix → K) (M : ι → Mask) (O : Finset Ix) (δ q : ℕ) :
    (Fin q → K) →ₗ[K] Probe ι O → K where
  toFun Q := test x w M δ Q
  map_add' Q R := by
    have h (k r j) : out x w (M k) δ (Q+R) r j =
        out x w (M k) δ Q r j + out x w (M k) δ R r j := by
      simp only [out,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    funext p
    simp only [test,h,Pi.add_apply]
    ring
  map_smul' s Q := by
    have h (k r j) : out x w (M k) δ (s • Q) r j = s * out x w (M k) δ Q r j := by
      simp only [out,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    funext p
    simp only [test,h,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def Dep (x w : Ix → K) (M : ι → Mask) (O : Finset Ix) (δ q : ℕ) :=
  ∃ Q : Fin q → K, Q ≠ 0 ∧ ∀ p : Probe ι O, test x w M δ Q p = 0

lemma kernel_dep (x : Ix → K) (M : ι → Mask) (δ : ℕ) (Q : Fin q → K) (ne : Q ≠ 0)
    (h : ∀ k, Kernel x (M k) O δ Q) : Dep x (lagrangeWeight x) M O δ q := by
  refine ⟨Q,ne,?_⟩
  rintro ⟨k,r,i,j,l⟩
  obtain ⟨a,b,e⟩ := h k r
  change (x i - x j) * (raw x (M k) δ Q r l - raw x (M k) δ Q r j) -
    (x l - x j) * (raw x (M k) δ Q r i - raw x (M k) δ Q r j) = 0
  rw [e i i.property,e j j.property,e l l.property]
  ring

variable {x y w z : Ix → K} {M : ι → Mask} {δ : ℕ}

lemma scale (h : Dep x w M O δ q) (s : K) :
    Dep x (fun i => s * w i) M O δ q := by
  obtain ⟨Q,nz,e⟩ := h
  have g (k r j) : out x (fun i => s * w i) (M k) δ Q r j = s * out x w (M k) δ Q r j := by
    rw [out,out,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨Q,nz,fun p => ?_⟩
  simp only [test,g]
  have h' := e p
  unfold test at h'
  linear_combination s * h'

lemma dep_affine (h : Dep x w M O δ q) (a b : Target O) (ne : x a ≠ x b) :
    ∃ Q : Fin q → K, Q ≠ 0 ∧ ∀ k r, ∃ α β : K, ∀ j, j ∉ O →
      out x w (M k) δ Q r j = α + x j * β := by
  obtain ⟨Q,nz,e⟩ := h
  refine ⟨Q,nz,fun k r => ?_⟩
  let F := out x w (M k) δ Q r
  let β := (F a - F b) / (x a - x b)
  refine ⟨F b - x b * β,β,fun j hj => ?_⟩
  have g := e (k,r,a,b,⟨j,hj⟩)
  change (x a - x b) * (F j - F b) - (x j - x b) * (F a - F b) = 0 at g
  have eq : β * (x a - x b) = F a - F b := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  change F j = F b - x b * β + x j * β
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination g - (x j - x b) * eq

lemma dep_iff : Dep x w M O δ q ↔ 0 < Module.finrank K (LinearMap.ker (linear x w M O δ q)) := by
  rw [Module.finrank_pos_iff]
  constructor
  · rintro ⟨Q,nz,h⟩
    exact ⟨⟨⟨Q,LinearMap.mem_ker.mpr (funext h)⟩,0,fun e => nz (congrArg Subtype.val e)⟩⟩
  · intro hn
    obtain ⟨Q,nz⟩ := exists_ne (0 : LinearMap.ker (linear x w M O δ q))
    exact ⟨Q.val,fun e => nz (Subtype.ext e),fun p => congrFun (LinearMap.mem_ker.mp Q.property) p⟩

variable [Algebra (ZMod 2) K] {u v : Ix → K}

lemma specialize [Fintype ι] (ind : AlgebraicIndependent (ZMod 2) u)
    (hx : ∀ i, Spec u v (x i) (y i)) (hw : ∀ i, Spec u v (w i) (z i))
    (h : Dep x w M O δ q) : Dep y z M O δ q := by
  apply dep_iff.mpr
  apply lt_of_lt_of_le (dep_iff.mp h)
  apply ker_le (v:=v) ind
  rintro ⟨k,r,i,j,l⟩ t
  have e (a : Ix) :
      Spec u v (out x w (M k) δ (Pi.single t 1) r a) (out y z (M k) δ (Pi.single t 1) r a) := by
    have eq (b : K) : ∑ e : Fin q, (Pi.single t 1 : Fin q → K) e * b ^ e.val = b ^ t.val := by
      simp [Pi.single_apply,ite_mul]
    simp only [out,eq]
    refine Spec.sum _ fun b _ => Spec.mul
      ((((hw b).mul ((hx b).pow _)).mul ((hx b).add (hx a))).mul ((hx b).pow _)) ?_
    cases M k b a
    · simpa using (Spec.zero (u:=u) (v:=v))
    · simpa using (Spec.one (u:=u) (v:=v))
  exact (((hx i).sub (hx j)).mul ((e l).sub (e j))).sub
    (((hx l).sub (hx j)).mul ((e i).sub (e j)))

theorem collapse [CharP K 2] [Fintype ι] (P : Pairs q) (e : Fin q)
    (ind : AlgebraicIndependent (ZMod 2) u) (h : Dep u (lagrangeWeight u) M O δ q) :
    Dep (P.endPt u) (P.weights u) M O δ q := by
  have g : Dep (P.start u e) (lagrangeWeight (P.start u e)) M O δ q :=
    specialize (v:=P.start u e) ind Spec.node
      (fun i => weight_spec ind Spec.node i (fun _ ne => (P.injective ind e).ne ne.symm)) h
  exact specialize ind (P.motion e) (P.scaled_weights ind e) (scale g (u (P.R e)))

#print axioms collapse
end
end Harborth.EvenStage.Nine.Limit
