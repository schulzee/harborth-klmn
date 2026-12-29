import NineRoot
import NineLocalWeights
namespace Harborth.EvenStage.Nine
open Harborth.Paper1 Harborth.OrderFree.Collision Finset Limit
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] {u : Ix → K}
set_option maxHeartbeats 1400000

/-- A source with a different bit supplies the nonzero residue. -/
theorem target_ne (ind : AlgebraicIndependent (ZMod 2) u)
    (M : Mask) (d : ℕ) {q₀ : ℕ} [NeZero q₀] (j i k : Ix) (ij : i ≠ j) (kj : k ≠ j)
    (p : M i j = true) (q : M k j = false) : raw u M d (Pi.single (0 : Fin q₀) 1) 0 j ≠ 0 := by
  have ik : i ≠ k := by rintro rfl; simp [p] at q
  let v : Ix → K := fun l => if l = k then u i else u l
  let δ := u i - u k
  have z : δ ≠ 0 := sub_ne_zero.mpr (ind.injective.ne ik)
  have cut (l : Ix) (li : l ≠ i) (lk : l ≠ k) : v i ≠ v l := by
    simpa [v,ik,lk] using ind.injective.ne li.symm
  have node (l : Ix) : Spec u v (u l) (v l) := Spec.node _
  let a := cutWeight v i k * v i^d * (v i + v j)
  have nz : a ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (cut_ne i k cut) (pow_ne_zero _ (by simpa [v,ik] using node_ne ind i)))
    exact mt CharTwo.add_eq_zero.mp (cut _ ij.symm kj.symm)
  have spec : Spec u v (δ * raw u M d (Pi.single (0 : Fin q₀) 1) 0 j) (∑ l : Ix, if l = i then a else 0) := by
    have val (l : Ix) : (∑ e : Fin q₀, (Pi.single 0 1 : Fin q₀ → K) e * u l ^ e.val) = 1 := by
      simp [Pi.single_apply]
    simp only [raw,Fin.val_zero,add_zero,val,mul_one,mul_sum]
    apply Spec.sum
    intro l _
    by_cases li : l = i
    · subst l
      simp only [p,Bool.toNat_true,Nat.cast_one,mul_one,← mul_assoc]
      exact ((joined ind node i k ik cut δ rfl z).mul ((node i).pow d)).mul ((node i).add (node j))
    rw [if_neg li]
    by_cases lk : l = k
    · subst l; simpa [q] using (Spec.zero (u:=u) (v:=v))
    have dist (s : Ix) (sl : s ≠ l) : v l ≠ v s := by
      by_cases sk : s = k
      · simpa [v,sk,lk] using ind.injective.ne li
      simpa [v,sk,lk] using ind.injective.ne sl.symm
    have gap : Spec u v δ 0 := by
      simpa [v,δ,ik] using (node i).sub (node k)
    have bit : Spec u v (M l j).toNat (M l j).toNat := by
      cases M l j <;> simp [Spec.zero,Spec.one]
    simpa using gap.mul ((((weight_spec ind node l dist).mul ((node l).pow d)).mul
      ((node l).add (node j))).mul bit)
  exact (mul_ne_zero_iff.mp (spec.ne ind (by simpa using nz))).2

#print axioms target_ne
end
end Harborth.EvenStage.Nine
