import EightTests
import EightDescent
import EightMoments
namespace Harborth.EvenStage.Eight
open Polynomial OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}
set_option maxHeartbeats 1600000

theorem translation (D : Data K (2*m+1) 8) (r : Fin (2*m+1)) (t : Fin 8)
    (φ : K →+* Fr K) (hx : ∀ i, φ (D.x i) = base (D.x i) + inc X)
    (hu : ∀ i, φ (D.u i) = base (D.u i))
    (J : Coeff K m 4 2) (hJ : J ∈ (D.along (root r t)).space m 4 2 1) (ne : J ≠ 0) :
    ∃ A : Arr K m, A ≠ 0 ∧ Eight.Fits (D.along (root r t)) A := by
  obtain ⟨A,N,z,F,nz,alt,cap,ev,red⟩ := Original.translate_row J ne φ
  refine ⟨A,nz,cap,alt,?_,?_⟩
  · intro p i q j pn ij bit
    have eq := red _ _ _ _ (hx p) (hx q) (hu i) (hu j)
    have c : EvenStage.eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0 :=
      hJ.1 _ _ _ _ pn ij bit
    have zero : F (D.u i) (D.x p) (D.u j) (D.x q) = 0 := by
      apply inc_inj
      rw [eq,c,map_zero,mul_zero,map_zero]
    exact (ev (D.u i) (D.x p) (D.u j) (D.x q)).trans (by rw [zero,coeff_zero])
  · intro c hc p q k l hp hq hk hl
    have key := Odd.pull_coeff (d:=4) D r t (F:=EvenStage.eval J) (G:=Eight.eval A)
      φ (inc X) 0 hx (by simp [hu])
      (fun i => F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)) N z
      (fun _ => ev _ _ _ _) (fun _ => red _ _ _ _ (hx _) (hx _) (hu _) (hu _))
      p q k l (fun p' hp' q' hq' k' hk' l' hl' => by
        rw [Odd.keySum_orig]
        exact hJ.2 c hc p' q' k' l' (by omega) (by omega) (by omega) (by omega))
    rw [Odd.keySum_quad] at key
    exact key

#print axioms translation
end
end Harborth.EvenStage.Eight
