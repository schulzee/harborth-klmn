import SplitAllTerminal
import SplitAllPole
import SplitAllWide
import SplitAllPieces

/-! Card 129. A schedule may choose either preparatory move at each stage. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n : ℕ}
set_option maxHeartbeats 1600000

def Prep (D : Data K m n) (r : Fin m) (A p b α R t : ℕ) : Prop :=
  ∀ {i j : ℕ} {J : Array4 K i j} {h : I i}, h.val = α → Peak J h →
    FaceCap J h A p b → (∀ y u v, J h y u v ≠ 0 → t ≤ u.val) → Crossing D J →
    Tests D.u D.x R b p (fun z i j => D.matrix r i z j) (face J h) → False

def Limits (a d C T : ℕ) (J : Array4 K m n) :=
  ∀ i j k l, J i j k l ≠ 0 → i.val+1 ≤ d+C ∧ k.val+1 ≤ a+T

variable {D : Data K (2*a+1) (2*d)} {r : Fin (2*a+1)} {t : Fin (2*d)}
  {J : Array4 K m n}

lemma initial (ha : 2 ≤ a) (hd : 2 ≤ d) (s : Start a d L J) :
    Limits a d (min L (a-2)) (min L (d-2)) J := by
  intro i j k l z
  have := s i j k l z
  unfold orig caps at this
  omega

variable [CharP K 2]
theorem move_row (cond : Conditions D r t L (value J)) (s : Start a d L J)
    (lim : Limits a d C T J) (ht : 2 ≤ T) (htd : T+2 ≤ d) (hta : T < a)
    (hl : T ≤ L) (admit : C ≤ T)
    (pass : Prep D r (d-1+C) (a-T-1) (d-T-2) (a-1+T) (d-1+T) T) :
    Limits a d C (T-1) J := by
  intro i j k l z
  have high := lim i j k l z
  refine ⟨high.1,?_⟩
  by_contra bad
  have ne : J ≠ 0 := fun e => z (by rw [e]; rfl)
  obtain ⟨h,col⟩ := peak ne
  have top : Peak (switch J) k := ⟨(fun w y u v nz => by have := lim u v w y nz;omega),⟨l,i,j,z⟩⟩
  obtain ⟨y,u,v,nz⟩ := col.nz
  have := lim h y u v nz
  refine pass (by omega : k.val = a-1+T) top ?_ ?_ (cond.cross D r t) ?_
  · intro y u v nz
    have hs := s u v k y nz
    have := lim u v k y nz
    unfold orig caps at hs
    omega
  · intro y u v nz
    have hs := s u v k y nz
    unfold orig at hs;omega
  intro f g b hf hg hb
  rw [← key_top D r t top (w:=h) col (a-T) b f g (by omega) (by omega)]
  exact key_zero cond T _ _ _ _ hl (by omega) (by omega) (by omega) (by omega)

theorem move_col (cond : Conditions D r t L (value J)) (s : Start a d L J)
    (lim : Limits a d C T J) (hc : 1 ≤ C) (hcd : C < d) (hca : C+2 ≤ a)
    (hl : C ≤ L) (admit : T ≤ C+1)
    (pass : Prep D.transpose t (a-1+T) (d-C-1) (a-C-2) (d-1+C) (a+C) C) :
    Limits a d (C-1) T J := by
  intro i j k l z
  have high := lim i j k l z
  refine ⟨?_,high.2⟩
  by_contra bad
  have ne : J ≠ 0 := fun e => z (by rw [e]; rfl)
  obtain ⟨w,row⟩ := peak (switch_ne ne)
  have top : Peak J i := ⟨(fun h y u v nz => by have := lim h y u v nz;omega),⟨j,k,l,z⟩⟩
  obtain ⟨y,u,v,nz⟩ := row.nz
  have := lim u v w y nz
  refine pass (by omega : i.val = d-1+C) top ?_ ?_ (cond.cross D r t).swap ?_
  · intro y u v nz
    have hs := s i y u v nz
    have := lim i y u v nz
    unfold orig caps at hs
    omega
  · intro y u v nz
    have hs := s i y u v nz
    unfold orig at hs;omega
  intro f g b hf hg hb
  rw [← key_top D.transpose t r top row (d-1-C) b f g (by omega) (by omega)]
  rw [show J = switch (switch J) from rfl, key_swap]
  exact key_zero cond C _ _ _ _ hl (by omega) (by omega) (by omega) (by omega)

#print axioms move_row
#print axioms move_col
end
end Harborth.EvenStage.Cluster
