import SplitAllSchedule
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n : ℕ}
set_option maxHeartbeats 1800000

def Finish (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d)) (L C T : ℕ) :=
  ∀ {m n : ℕ} {J : Array4 K m n}, Alt4 J → Conditions D r t L (value J) →
    Start a d L J → Limits a d C T J → J = 0

lemma fall {A B : Array4 K m n} (s : Start a d L A) (lim : Limits a d C T A)
    (src : ∀ i j k l, B i j k l ≠ 0 → Source A i j k l)
    (i j k l) (z : B i j k l ≠ 0) : i.val+(k.val+1-a)+1 ≤ d+C ∧ k.val+1 ≤ a+T := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=k.val+1-a) (src i j k l z) (by
    rintro u ⟨p,q,e,_,ne⟩
    have := s p q k l ne
    unfold orig at this
    omega)
  have := lim p q k l ne
  omega

section
variable [CharP K 2] {D : Data K (2*a+1) (2*d)} {r : Fin (2*a+1)} {t : Fin (2*d)}
theorem Finish.row (nextStep : Finish D r t L C (T-1))
    (ht : 2 ≤ T) (htd : T+2 ≤ d) (hta : T < a) (hl : T ≤ L) (admit : C ≤ T)
    (pass : Prep D r (d-1+C) (a-T-1) (d-T-2) (a-1+T) (d-1+T) T) :
    Finish D r t L C T :=
  fun alt cond s lim => nextStep alt cond s (move_row cond s lim ht htd hta hl admit pass)

theorem Finish.col (nextStep : Finish D r t L (C-1) T)
    (hc : 1 ≤ C) (hcd : C < d) (hca : C+2 ≤ a) (hl : C ≤ L) (admit : T ≤ C+1)
    (pass : Prep D.transpose t (a-1+T) (d-C-1) (a-C-2) (d-1+C) (a+C) C) :
    Finish D r t L C T :=
  fun alt cond s lim => nextStep alt cond s (move_col cond s lim hc hcd hca hl admit pass)
end

variable (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d))
include hx hu ha hd ld ho adj

theorem empty_row (low : T ≤ 1) : Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  by_contra ne
  obtain ⟨B,bn,ba,bs,bc⟩ := shift_rows D hx hu r t J ne alt cond
  have src : ∀ k l i j, switch B k l i j ≠ 0 → Source (switch J) k l i j :=
    fun k l i j => bs i j k l
  have cap := first (flip_start s) src
  have lim' : Limits d a T C (switch J) := fun k l i j nz => (lim i j k l nz).symm
  apply bn
  refine row_terminal D hx hu (by omega) (by omega) ld ho adj r t B ba ?_ bc
  intro i j k l z
  have h := cap.1 i j k l z
  have b := fall (flip_start s) lim' src k l i j z
  have e := fall (flip_start s) lim' src l k j i (by change B j i l k ≠ 0; rwa [ba.1])
  unfold caps at h
  unfold PoleCoefficients.Allowed PoleCoefficients.Fits
  omega

include la in
theorem empty_col : Finish D r t L 0 T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  by_contra ne
  obtain ⟨B,bn,ba,bs,bc⟩ := shift_cols D hx hu r t J ne alt cond
  apply bn
  refine column_terminal D hx hu ha hd la ld ho adj r t B ba ⟨(first s bs).1,?_⟩ bc
  intro i j k l z
  have := fall s lim bs i j k l z
  omega

omit hx hu ld adj in
theorem schedule_zero (pos : 0 < L)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (done : Finish D r t L (min L (a-2)) (min L (d-2))) :
    (D.along P).space a d L 1 = ⊥ := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  obtain ⟨o,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Data.along,Data.space_path 1 D ho hp (path_root r t)]
  apply eq_bot_iff.mpr
  intro J mem
  have s : Start a d (o+1) (Original.expand J) := Original.support J
  have z := done (Original.expanded_alt J) (original_conditions D r t J mem) s
    (initial (by omega) (by omega) s)
  change J = 0
  funext i
  rw [← Original.extractAtom J i,z]
  rfl

#print axioms empty_row
#print axioms empty_col
#print axioms schedule_zero
end
end Harborth.EvenStage.Cluster
