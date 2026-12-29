import PencilSpectralPropagation
import PencilRestriction
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  {L : Labels K a b c} {y z : E a b c → K}

omit [CharP K 2] in
lemma Test.sub (hy : Test L y) (hz : Test L z) : Test L (y-z) := by
  intro u v
  have ite_sub (P : Prop) [Decidable P] (x w : K) :
      (if P then x-w else 0) = (if P then x else 0) - (if P then w else 0) := by
    split <;> simp
  simp only [Pi.sub_apply,mul_sub,sub_mul,ite_sub,Finset.sum_sub_distrib]
  rw [sub_add_sub_comm,hy u v,hz u v,sub_self]

def evalMap (L : Labels K a b c) : (Mon a b c → K) →ₗ[K] (E a b c → K) where
  toFun := evalEdge L
  map_add' f g := by ext; simp [evalEdge,add_mul,Finset.sum_add_distrib]
  map_smul' r f := by ext; simp [evalEdge,mul_assoc,Finset.mul_sum]

lemma test_eval (L : Labels K a b c) (f : Mon a b c → K) : Test L (evalEdge L f) := by
  intro u
  have h := fun w : Mon a b c => stars (product_cycle L (a:=a) (b:=b) (c:=c)
      (A:=a) (B:=b) (C:=c) (by omega) (by omega) (by omega) w u)
  have aux {I : Type} [Fintype I] (g : I → E a b c)
      (hz : ∀ w : Mon a b c, ∑ p, μ L (g p) * ev L w (g p) * ev L u (g p) = 0) :
      ∑ p, μ L (g p) * evalEdge L f (g p) * ev L u (g p) = 0 := by
    simp only [evalEdge,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro w _
    rw [← mul_zero (f w),← hz w, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  exact cycle_of_stars _ (fun i => aux (starA i) (fun w => (h w).1 i))
    (fun j => aux (starB j) (fun w => (h w).2.1 j))
    (fun k => aux (starC k) (fun w => (h w).2.2 k))

variable [Infinite K]

theorem interpolate (hy : Test L y) : ∃ f : Mon a b c → K, evalEdge L f = y := by
  let T := (LinearMap.funLeft K K (@key a b c)).comp (evalMap L)
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    refine eval_zero L (f:=f) ?_ (by omega) (by omega) (by omega)
    exact determine (test_eval L f) (fun q => congrFun hf q)
  have surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T)
      (by rw [Module.finrank_pi,Module.finrank_pi,mon_card,card])).mp hinj
  obtain ⟨f,hf⟩ := surj (y ∘ key)
  refine ⟨f,sub_eq_zero.mp (determine ((test_eval L f).sub hy) ?_)⟩
  exact fun q => sub_eq_zero.mpr (congrFun hf q)

theorem operator {Y : E a b c → Vec K (h a b c)}
    (hy : ∀ i, Test L (fun e => Y e i)) :
    ∃ M : Module.End K (Vec K (h a b c)), ∀ e, M (row L a b c e) = Y e := by
  choose f hf using fun i => interpolate (hy i)
  let M : Matrix (Fin (h a b c)) (Fin (h a b c)) K :=
    Matrix.of fun i j => f i (monIdx a b c j)
  refine ⟨M.mulVecLin,fun e => ?_⟩
  funext i
  have he := congrFun (hf i) e
  unfold evalEdge at he
  rw [← (monIdx a b c).sum_comp] at he
  exact he

#print axioms operator
end
end Harborth.BasePaper.Pencil.Spectrum
