import NineDirectionEval
namespace Harborth.EvenStage.Nine.Direction
open Finset Eight Harborth.ParallelSmallOdd
noncomputable section
variable {K I : Type} {n : ℕ} [Field K] [NeZero n] [Infinite K]
abbrev Vec (K : Type) := Position → K
abbrev Coef (K : Type) (n : ℕ) := Fin n → Vec K
variable (F : Subfield K) (s : I → K) (hs : AlgebraicIndependent F s)
    (S : Finset I) (size : 2*n ≤ S.card)
include hs size

omit [Infinite K] [NeZero n] in
lemma zero_on (L : Coef K n) (h : ∀ a ∈ S, atY L (s a) = 0) : L = 0 := by
  let e := (Fintype.equivFin S).symm
  have inj := hs.injective.comp (Subtype.val_injective.comp e.injective)
  apply funext
  exact series_inj inj (c:=L) (by simp; omega) (fun i => h _ (e i).property)

lemma select (L : Coef K n) (v : I → Vec K) (hv : ∀ a j, v a j ∈ F)
    (p : Fin n → K)
    (h : ∀ a ∈ S, (∑ i, s a ^ i.val * p i) • v a = atY L (s a)) :
    ∃ a ∈ S, ∀ i, p i • v a = L i := by
  by_cases z : p = 0
  · have ne : S.Nonempty := card_pos.mp (by have := NeZero.ne n; omega)
    obtain ⟨a,ha⟩ := ne
    have zl := zero_on F s hs S size L (fun b hb => by rw [← h b hb,z]; simp)
    exact ⟨a,ha,by simp [z,zl]⟩
  obtain ⟨a,ha,_,e⟩ := proportional F s hs L S v hv p z size h
  exact ⟨a,ha,e⟩

lemma slope (L R : Coef K n) (x : I → K) (hx : ∀ a, x a ∈ F)
    (h : ∀ a ∈ S, x a • atY L (s a) = atY R (s a)) :
    ∃ a ∈ S, ∀ i, x a • L i = R i := by
  by_cases z : L = 0
  · obtain ⟨a,ha⟩ := card_pos.mp (by have := NeZero.ne n; omega : 0 < S.card)
    have zr := zero_on F s hs S size R (fun b hb => by rw [← h b hb,z]; simp [atY])
    exact ⟨a,ha,by simp [z,zr]⟩
  let T (a : I) : Vec K →ₗ[K] Vec K := x a • LinearMap.id
  have ht : ∀ a v, (∀ i, v i ∈ F) → ∀ j, T a v j ∈ F :=
    fun a v hv j => F.mul_mem (hx a) (hv j)
  obtain ⟨a,ha,_,eq⟩ := common_map F s hs T ht L z R S h size (by
    intro a _ b _ ne v e
    have nz : x a ≠ x b := by intro r; apply ne; unfold T; rw [r]
    have g : (x a - x b) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr e
    exact (smul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr nz))
  exact ⟨a,ha,eq⟩

end
end Harborth.EvenStage.Nine.Direction
