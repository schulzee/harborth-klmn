import ParallelSmallOddDescent

/-! The first and second boundary tests. Use the explicit grid lift as
the common return chain at *all* degrees. The exceptional extreme terms
then vanish directly against the mixed zeros for A and B. The constant
grid-grid form E commutes with the moment test. -/
namespace Harborth.ParallelSmallOdd
open Finset
noncomputable section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n : ℕ}

lemma moment_map (x : Fin n → K) (M : Fin n → Fin n → V) (f : V →ₗ[K] W) (r s) :
    moment x (fun i j => f (M i j)) r s = f (moment x M r s) := by
  simp only [moment,map_sum,map_smul]

lemma moment_flip (x : Fin n → K) (M : Fin n → Fin n → V) (r s) :
    moment x M r s = moment x (fun i j => M j i) s r := by
  simp only [moment,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

def graph (D : Submodule K V) (f : V →ₗ[K] W) : Submodule K (V × W) where
  carrier := {p | p.1 ∈ D ∧ p.2 = f p.1}
  zero_mem' := ⟨D.zero_mem,(map_zero _).symm⟩
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩ ⟨u,v⟩
    exact ⟨D.add_mem x u, by simpa only [Prod.fst_add,Prod.snd_add,map_add] using congrArg₂ (· + ·) y v⟩
  smul_mem' := by
    rintro c ⟨a,b⟩ ⟨x,y⟩
    exact ⟨D.smul_mem _ x,by simpa only [Prod.smul_fst,Prod.smul_snd,map_smul] using congrArg (c • ·) y⟩

theorem joint {h : ℕ} {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (D : Submodule K V) (A B : Fin (2*h+1) → V →ₗ[K] W) (E : V →ₗ[K] W)
    (sep : ∀ i v, v ∈ D → A i v = B i v + E v → v = 0)
    (M : Fin (2*h+1) → Fin (2*h+1) → V)
    (diag : ∀ i j, M i j ∈ D)
    (compat : ∀ i j, A i (M i j) = B j (M i j) + E (M i j))
    (total : ∀ r s, r+s < 2*h → moment x M r s = 0)
    (left : ∀ i s, s < h → ∑ j, wt x s j • A i (M i j) = 0)
    (right : ∀ j r, r < h → ∑ i, wt x r i • B j (M i j) = 0) :
    ∀ i j, M i j = 0 := by
  let H i j := A i (M i j)
  let P i j := (M i j,H i j)
  have deg (r s : ℕ) (l : r+s < 2*h) : moment x H r s = 0 := by
    by_cases low : s < h
    · exact sum_eq_zero fun i _ => by simp only [H,left i s low,smul_zero]
    have eq : H = (fun i j => B j (M i j)) + (fun i j => E (M i j)) := by
      funext i j; exact compat i j
    rw [eq,show moment x ((fun i j => B j (M i j)) + (fun i j => E (M i j))) r s =
        moment x (fun i j => B j (M i j)) r s + moment x (fun i j => E (M i j)) r s by
          simp only [moment,Pi.add_apply,smul_add,sum_add_distrib],
      moment_map,total r s l,map_zero,add_zero,moment_flip]
    exact sum_eq_zero fun j _ => by simp only [right j r (by omega),smul_zero]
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

#print axioms joint
end
end Harborth.ParallelSmallOdd
