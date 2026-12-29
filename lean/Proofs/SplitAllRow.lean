import SplitAllE3
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u : ℕ}
set_option maxHeartbeats 2500000

lemma kill_row [CharP K 2] {D : Data K (2*a+1) (2*d)}
    {r : Fin (2*a+1)} {t : Fin (2*d)} {J : Array4 K m n} {h : I n}
    (cond : Conditions D r t L (value J)) (cap : SumCaps a d L (switch J))
    (top : Peak (switch J) h) (eq : h.val+1 = a+u) (hu : u ≤ L) (ha : u < a)
    (hd : u+2 ≤ d) (small : ∀ i j k l, J i j k l ≠ 0 → k = h → i.val ≤ A)
    (zero : ∀ f g l, f+u+2 ≤ d → g+1 ≤ d+u → l ≤ a+u →
      piece D.transpose (diff D.transpose t r) J f g (a-u) l = 0)
    (pass : Wide.Pass D r A (a-u-1) (d-u-2) (a-1+u) (d-1+u)) : False := by
  refine pass (by omega : h.val = a-1+u) top ?_ (cond.cross D r t) ?_
  · intro l i j z
    have := cap h l i j z
    unfold caps at this
    exact ⟨small i j h l z rfl,by omega,by omega⟩
  intro f g l hf hg hl
  have e := key_zero cond u (a-u) l f g hu (by omega) (by omega) (by omega) (by omega)
  rw [pieces,show switch (switch J) = J from rfl,zero _ _ _ (by omega) (by omega) (by omega),add_zero,
    piece_top _ _ top _ _ _ _ (by omega)] at e
  exact e

theorem row_finish (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d)) (lc : C ≤ 4)
    (passes : ∀ u, 2 ≤ u → u ≤ T → u ≤ L → u+2 ≤ d →
      Wide.Pass D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u)) :
    Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  by_contra ne
  obtain ⟨B,bn,ba,bs,bc⟩ := shift_cols D hx hu r t J ne alt cond
  have cap := first s bs
  have early (i j k l) (nz : B i j k l ≠ 0) : k.val ≤ a+1 := by
    obtain ⟨h,top⟩ := peak (switch_ne bn)
    have ge := top.top k l i j nz
    by_contra bad
    obtain ⟨y,v,w,z⟩ := top.nz
    have e := cap.1 h y v w z
    have := fall s lim bs v w h y z
    unfold caps at e
    let u := h.val+1-a
    have ht : 3 ≤ u := by unfold u;omega
    have eq : h.val+1 = a+u := by unfold u;omega
    have pass : Wide.Pass D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u) := passes u (by omega) (by omega) (by omega) (by omega)
    rw [if_neg (by omega : u ≠ 2)] at pass
    refine kill_row bc cap.1 top eq (by omega) (by omega) (by omega) ?_ ?_ pass
    · intro i j k l z eq'
      subst k
      have := fall s lim bs i j h l z
      omega
    refine e3_piece D r t B ha hd la ld ht (by omega) (by omega) hx hu bc cap.1 ?_
    intro i j k l z
    have := top.top k l i j z
    have := fall s lim bs i j k l z
    have := cap.2 i j k l z
    omega
  obtain ⟨U,un,ua,us,uc⟩ := shift_rows D hx hu r t B bn ba bc
  have cc := second cap us
  have low (i j k l) (z : U i j k l ≠ 0) :
      k.val ≤ a+1 ∧ (d+2 ≤ i.val → k.val+i.val+1 ≤ a+d) := by
    obtain ⟨p,q,nz,b,e⟩ := source_bound cap us i j k l z
    have := early i j p q nz
    have := fall s lim bs i j p q nz
    omega
  have late (i j k l) (nz : U i j k l ≠ 0) : k.val ≤ a := by
    obtain ⟨h,top⟩ := peak (switch_ne un)
    have ge := top.top k l i j nz
    by_contra bad
    obtain ⟨y,v,w,z⟩ := top.nz
    have e := cc h y v w z
    have := low v w h y z
    obtain ⟨p,q,nz',b,le⟩ := source_bound cap us v w h y z
    have := fall s lim bs v w p q nz'
    unfold caps at e
    have pass : Wide.Pass D r (if (2:ℕ) = 2 then d-1 else d-1+C-2) (a-2-1) (d-2-2) (a-1+2) (d-1+2) := passes 2 (by omega) (by omega) (by omega) (by omega)
    rw [if_pos rfl] at pass
    refine kill_row uc cc top (by omega) (by omega) (by omega) (by omega) ?_ ?_ pass
    · intro i j k l z eq'
      subst k
      obtain ⟨p,q,nz,b,e⟩ := source_bound cap us i j h l z
      have := early i j p q nz
      omega
    exact fun f g l hf hg hl => e2_piece D r t U ha hd la ld (by omega) hx hu uc cc low
      f g l (by omega) (by omega) hl
  apply un
  refine row_terminal D hx hu (by omega) (by omega) ld ho adj r t U ua ?_ uc
  intro i j k l z
  have h := cc k l i j z
  have := late i j k l z
  have := late j i l k (by rwa [ua.1])
  have := low i j k l z
  unfold caps at h
  unfold PoleCoefficients.Allowed PoleCoefficients.Fits
  omega

#print axioms row_finish
end
end Harborth.EvenStage.Cluster
