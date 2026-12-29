import ParallelSmallOddSeries
import ParallelSmallOddSpoke

namespace Harborth.ParallelSmallOdd
open Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {l m d b h : ℕ}

lemma first_inj {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    {A : Fin (h+1) → Fin (h+1) → V} {L R : Fin h → V}
    (e : ∀ i j, first A L R (x i) (x j) = 0) : A = 0 ∧ L = 0 ∧ R = 0 := by
  have aux (B : Fin (h+1) → Fin (h+1) → V) (U W : Fin h → V)
      (z : ∀ i j, first B U W (x i) (x j) = 0) : U = 0 := by
    funext k
    apply series_inj hx (m:=h) (c:=U) (by omega) _ k
    intro i
    have hk := k.isLt
    have t := first_moment hx B U W (x i) (s:=h-1) (by omega)
    simpa only [z,smul_zero,sum_const_zero,if_pos (show h-1+1=h by omega)] using t.symm
  have u := aux A L R e
  have v := aux (fun k l => A l k) R L (fun i j => (first_flip A L R _ _).symm.trans (e j i))
  refine ⟨?_,u,v⟩
  subst L; subst R
  funext k l
  exact core_inj hx (A:=A) (fun i j => by simpa [first,series] using e i j) k l

namespace Grid
variable [CharP K 2] (G : Grid K l m) (D : TripArc.Stars l m (2*h+1))

theorem order_one (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (A : Fin (h+1) → Fin (h+1) → Box K (b+1)) (L R : Fin h → Box K (b+1))
    (zero : ∀ i j u v, u = v ∨ D.matrix K (starC i u) (starC j v) ≠ 0 →
      ev _ (G.w u) (G.w v) (first A L R (x i) (x j)) = 0)
    (left : ∀ i u v, D.matrix K (starC i u) (.inl v) ≠ 0 →
      vec _ (fun r => G.w u ^ r) (fun r => lift d r (G.t v.2) (G.s v.1)) (series L (x i)) = 0)
    (right : ∀ j v u, D.matrix K (.inl v) (starC j u) ≠ 0 →
      vec _ (fun r => lift d r (G.t v.2) (G.s v.1)) (fun r => G.w u ^ r) (series R (x j)) = 0) :
    A = 0 ∧ L = 0 ∧ R = 0 := by
  apply first_inj hx
  apply G.spoke_test D hd hm hl hx _ zero (fun _ _ e => first_total hx A L R e)
  · intro i s hs u v a
    rw [first_moment hx A L R _ hs]
    split
    · exact left i u v a
    · exact map_zero _
  · intro j r hr v u a
    simp_rw [first_flip A]
    rw [first_moment hx _ R L _ hr]
    split
    · exact right j v u a
    · exact map_zero _

theorem order_zero (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (A : Fin (h+1) → Fin (h+1) → Box K (b+1))
    (zero : ∀ i j u v, u = v ∨ D.matrix K (starC i u) (starC j v) ≠ 0 →
      ev _ (G.w u) (G.w v) (core A (x i) (x j)) = 0) : A = 0 := by
  refine (G.order_one D hd hm hl hx A 0 0 ?_ ?_ ?_).1
  · intro i j u v p
    simpa [first,series] using zero i j u v p
  · intros; simp [series]
  · intros; simp [series]

#print axioms order_zero
#print axioms order_one
end Grid
end
end Harborth.ParallelSmallOdd
