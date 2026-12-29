import TripPeelLocal
import TripDelete
namespace Harborth.TripArc.Peel
open Harborth.Upper Harborth.MainConjecture Cut Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ}

def star (v : Fin n) (i : Fin (l+m)) : Edge l m n := cutC.edge (v,i)

theorem split_star (v : Fin n) (g : Edge l m n → ℕ) :
    (∑ i, g (star v i)) =
      (∑ i : Fin l, g (.inr (.inr (v,i)))) + (∑ j : Fin m, g (.inr (.inl (j,v)))) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=l) (n:=m)),Fintype.sum_sum_type]
  simp [star,cutC,merge,ca,bc,Cut.flip]

theorem separate (u v : Fin (n+2)) (h : u ≠ v) :
    ∃ c : Fin n ↪ Fin (n+2), (∀ i, u ≠ c i ∧ v ≠ c i) ∧
      ∀ g : Fin (n+2) → ℕ, (∑ i, g i) = g u + g v + ∑ i, g (c i) := by
  let S := (univ.erase u).erase v
  have hv : v ∈ univ.erase u := by simp [Ne.symm h]
  have size : S.card = n := by
    unfold S
    rw [card_erase_of_mem hv,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = n by simpa)).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),?_,?_⟩
  · intro i
    have b := (e i).property
    simp only [S,mem_erase,mem_univ,and_true] at b
    exact ⟨b.2.symm,b.1.symm⟩
  · intro g
    have a := add_sum_erase _ g (mem_univ u)
    have b := add_sum_erase _ g hv
    have z : ∑ i, g (e i).val = ∑ i ∈ S, g i := by
      rw [Equiv.sum_comp e (fun i => g i.val)]
      exact sum_coe_sort S g
    change _ = g u + g v + ∑ i, g (e i).val
    rw [z,add_assoc,show g v + ∑ i ∈ S, g i = _ from b,a]

theorem by_star (g : Edge l m n → ℕ) :
    (∑ e, g e) = (∑ i : Fin l, ∑ j : Fin m, g (.inl (i,j))) +
      ∑ v : Fin n, ∑ i, g (star v i) := by
  simp_rw [split_star _ g]
  rw [sum_add_distrib, Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm (f:=fun j v => g (.inr (.inl (j,v)))),add_comm (∑ v, ∑ i, g (.inr (.inr (v,i))))]

abbrev rest (l m : ℕ) (c : Fin n ↪ Fin (n+2)) :=
  Drawing.edges (Function.Embedding.refl (Fin l)) (Function.Embedding.refl (Fin m)) c

theorem split_sum {u v : Fin (n+2)} {c : Fin n ↪ Fin (n+2)}
    (part : ∀ g : Fin (n+2) → ℕ, (∑ i, g i) = g u + g v + ∑ i, g (c i))
    (g : Edge l m (n+2) → ℕ) :
    (∑ e, g e) = (∑ e, g (rest l m c e)) +
      (∑ i, g (star u i)) + ∑ i, g (star v i) := by
  rw [by_star g,part (fun a => ∑ i, g (star a i)),by_star (fun e => g (rest l m c e))]
  have a (v : Fin n) : (∑ i, g (rest l m c (star v i))) = ∑ i, g (star (c v) i) := by
    rw [split_star v (fun e => g (rest l m c e)),split_star (c v) g]
    rfl
  simp_rw [a]
  change _ = ((∑ i : Fin l, ∑ j : Fin m, g (.inl (i,j))) + _) + _ + _
  omega

def loss (D : Drawing l m (n+2)) (c : Fin n ↪ Fin (n+2)) (v : Fin (n+2)) :=
  ∑ e, ∑ i, score D (rest l m c e) (star v i)

theorem split_count (D : Drawing l m (n+2)) (u v : Fin (n+2)) (c : Fin n ↪ Fin (n+2))
    (part : ∀ g : Fin (n+2) → ℕ, (∑ i, g i) = g u + g v + ∑ i, g (c i)) :
    count (D.pull (.refl _) (.refl _) c) + loss D c u + loss D c v ≤ count D := by
  have a := all_double D
  rw [split_sum part (fun e => ∑ f, score D e f)] at a
  simp_rw [split_sum part (score D _), sum_add_distrib] at a
  have b := all_double (D.pull (.refl _) (.refl _) c)
  have t (e f) : score (D.pull (.refl _) (.refl _) c) e f = score D (rest l m c e) (rest l m c f) := by
    simp only [score,Drawing.pull_hits,rest]
  simp_rw [t] at b
  have rev (w : Fin (n+2)) :
      (∑ i, ∑ e, score D (star w i) (rest l m c e)) = loss D c w := by
    rw [sum_comm]; unfold loss; simp_rw [score_symm D (star w _)]
  rw [rev u,rev v] at a
  unfold loss at *
  omega
