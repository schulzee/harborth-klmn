import ParallelSmallOddSpoke

/-! Section 5. The two triangular families of mixed moments suffice for
diagonal descent. Their pointwise counterparts are unnecessary here. -/
namespace Harborth.ParallelSmallOdd
open Harborth.BasePaper.Pencil Harborth.Upper Finset
noncomputable section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem joint_total {h : ℕ} {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (D : Submodule K V) (A B : Fin (2*h+1) → V →ₗ[K] W) (E : V →ₗ[K] W)
    (sep : ∀ i v, v ∈ D → A i v = B i v + E v → v = 0)
    (M : Fin (2*h+1) → Fin (2*h+1) → V)
    (diag : ∀ i j, M i j ∈ D)
    (compat : ∀ i j, A i (M i j) = B j (M i j) + E (M i j))
    (total : ∀ r s, r+s < 2*h → moment x M r s = 0)
    (left : ∀ r s, r+s < 2*h → s < h → moment x (fun i j => A i (M i j)) r s = 0)
    (right : ∀ r s, r+s < 2*h → r < h → moment x (fun i j => B j (M i j)) r s = 0) :
    ∀ i j, M i j = 0 := by
  let H i j := A i (M i j)
  let P i j := (M i j,H i j)
  have deg (r s : ℕ) (l : r+s < 2*h) : moment x H r s = 0 := by
    by_cases low : s < h
    · exact left r s l low
    have eq : H = (fun i j => B j (M i j)) + (fun i j => E (M i j)) := by
      funext i j; exact compat i j
    rw [eq,show moment x ((fun i j => B j (M i j)) + (fun i j => E (M i j))) r s =
        moment x (fun i j => B j (M i j)) r s + moment x (fun i j => E (M i j)) r s by
          simp only [moment,Pi.add_apply,smul_add,sum_add_distrib],
      moment_map,total r s l,map_zero,add_zero]
    exact right r s l (by omega)
  have z := descent hx (fun i => graph D (A i)) (fun j => graph D (B j + E))
    (by
      rintro i ⟨v,w⟩ ⟨e,a⟩ ⟨_,b⟩
      have t := sep i v e (a.symm.trans b)
      exact Prod.ext t (a.trans (by simp [t]))) P
    (fun i j => ⟨diag i j,rfl⟩) (fun i j => ⟨diag i j,compat i j⟩)
    (by
      intro r s e
      apply Prod.ext
      · simpa only [moment,P,Prod.fst_sum,Prod.smul_fst,Prod.fst_zero] using total r s (by omega)
      · simpa only [moment,P,Prod.snd_sum,Prod.smul_snd,Prod.snd_zero] using deg r s (by omega))
  exact fun i j => congrArg Prod.fst (z i j)

namespace Grid
variable [CharP K 2] {l m d b h : ℕ} (G : Grid K l m)
variable (D : TripArc.Stars l m (2*h+1))
theorem spoke_total (hd : 0 < d) (hm : m = 2*d) (hl : l + 2*d = 2*b+3)
    {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (M : Fin (2*h+1) → Fin (2*h+1) → Box K (b+1))
    (zero : ∀ i j u v, u = v ∨ D.matrix K (starC i u) (starC j v) ≠ 0 →
      ev _ (G.w u) (G.w v) (M i j) = 0)
    (total : ∀ r s, r+s < 2*h → moment x M r s = 0)
    (left : ∀ r s, r+s < 2*h → s < h →
      moment x (fun i j => pair (G.S i) (G.U d) D b (M i j)) r s = 0)
    (right : ∀ r s, r+s < 2*h → r < h →
      moment x (fun i j => pair (G.U d) (G.S j) D b (M i j)) r s = 0) :
    ∀ i j, M i j = 0 := by
  apply joint_total hx (G.diag b) (fun i => pair (G.S i) (G.U d) D b)
    (fun j => pair (G.U d) (G.S j) D b) (pair (G.U d) (G.U d) D b)
    (G.separated D hd hm hl) M _ _ total left right
  · intro i j
    exact fun u => zero i j u u (.inl rfl)
  · intro i j
    have t := G.balance D hd hm hl i j (M i j)
    rw [pair_zero (G.S i) (G.S j) D (M i j) (fun u v e => zero i j u v (.inr e)),zero_add] at t
    funext a c
    have v := congrFun (congrFun t a) c
    simp only [Pi.add_apply,Pi.zero_apply] at v
    exact sub_eq_zero.mp ((CharTwo.sub_eq_add _ _).trans v)

#print axioms spoke_total
end Grid
end
end Harborth.ParallelSmallOdd
