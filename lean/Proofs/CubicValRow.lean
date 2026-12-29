import CubicValProbe
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {u : Fin 8 → k} {T : Tournament (Fin 8)} {f : Tri L 8} {w r : L} {ρ : Fin 4 → L}

structure Valid (u : Fin 8 → k) (T : Tournament (Fin 8)) (f : Tri L 8)
    (w r : L) (ρ : Fin 4 → L) : Prop where
  sym : Tri.Sym f
  cap : ∀ i j, f i j ≠ 0 → i.val+j.val ≤ 4
  low : ∀ p ≤ 3, ∀ q ≤ 3, test (algebraMap k L ∘ u) T f p q = 0
  high : ∀ q : Fin 4, w * test (algebraMap k L ∘ u) T f 4 q.val = ρ q
  lead : w * f 4 0 = r

variable (V : Valid u T f w r ρ)
include V
lemma Valid.symm (π : L →ₗ[k] k) : Tri.Sym (project π w f) :=
  fun i j => by simp [project,V.sym i j]

lemma Valid.bound (π : L →ₗ[k] k) :
    ∀ i j, project π w f i j ≠ 0 → i.val+j.val ≤ 4 := by
  intro i j nz
  exact V.cap i j fun z => nz (by simp [project,z])

variable [CharP k 2] (hu : Function.Injective u) (ind : SixColumn.Independent u)
include hu ind

theorem Valid.kill (π : L →ₗ[k] k) (z : ∀ j, π (ρ j) = 0) (e : π r = 0) :
    project π w f = 0 := by
  apply detector_zero hu ind T (V.symm π) (V.bound π)
  · intro p hp q hq
    rw [← map_test,V.low p hp q hq,mul_zero,map_zero]
  · rw [project,V.lead,e]
  intro j
  rw [← map_test,V.high,z]

theorem Valid.test_rep (S : Tournament (Fin 8)) (q : Fin 4) :
    ∃ (a : k) (b : Fin 4 → k), Decomp ρ r
      (w * test (algebraMap k L ∘ u) S f 4 q.val) a b := by
  apply decompose
  intro π z e
  rw [map_test,V.kill hu ind π z e]
  simp [test,response,Tri.value]

theorem Valid.test3_rep (p q : ℕ) :
    ∃ (a : k) (b : Fin 4 → k), Decomp ρ r
      (w * test3 (algebraMap k L ∘ u) T f p q) a b := by
  apply decompose
  intro π z e
  change π (w * probe _ _ _ _ _ 2) = 0
  rw [map_probe,V.kill hu ind π z e]
  simp [probe,response,Tri.value]

theorem Valid.choose_test :
    ∃ (p q : ℕ) (a : k) (b : Fin 4 → k), p+q ≤ 6 ∧ Decomp ρ r
      (w * test3 (algebraMap k L ∘ u) T f p q) a b ∧ a ≠ 0 := by
  let I := {z : ℕ × ℕ // z.1 + z.2 ≤ 6}
  let _ : Nonempty I := ⟨⟨(0,0),by decide⟩⟩
  let x := fun i : I => w * test3 (algebraMap k L ∘ u) T f i.val.1 i.val.2
  have det (π : L →ₗ[k] k) (_ : ∀ j, π (ρ j) = 0) (z : ∀ i, π (x i) = 0) : π r = 0 := by
    have h : project π w f = 0 := by
      apply detector_three hu ind T (V.symm π) (V.bound π)
      intro p q hp
      change probe _ _ _ _ _ 2 = 0
      rw [← map_probe]
      exact z ⟨(p,q),hp⟩
    rw [← V.lead]
    exact congrFun (congrFun h 4) 0
  obtain ⟨i,a,b,e,n⟩ := select (fun i : I => V.test3_rep hu ind i.val.1 i.val.2) det
  exact ⟨_,_,a,b,i.property,e,n⟩

theorem Valid.zero (nw : w ≠ 0) (z : ρ = 0) (e : r = 0) : f = 0 := by
  funext i j
  change f i j = 0
  by_contra n
  obtain ⟨π,np⟩ := Module.Projective.exists_dual_ne_zero k (mul_ne_zero nw n)
  exact np (congrFun (congrFun (V.kill hu ind π (by simp [z]) (by simp [e])) i) j)

#print axioms Valid.choose_test
end
end Harborth.BasePaper.Spoke.Cubic.Val

