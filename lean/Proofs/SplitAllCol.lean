import SplitAllD
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u : ℕ}
set_option maxHeartbeats 2500000

lemma kill_col [CharP K 2] {D : Data K (2*a+1) (2*d)}
    {r : Fin (2*a+1)} {t : Fin (2*d)} {J : Array4 K m n} {h : I m}
    (cond : Conditions D r t L (value J)) (cap : SumCaps a d L (switch J))
    (top : Peak J h) (eq : h.val+1 = d+u) (hu : u ≤ L) (ha : u+2 ≤ a)
    (hd : u < d) (small : ∀ i j k l, J i j k l ≠ 0 → i = h → k.val ≤ A)
    (zero : ∀ k l g, k+u+2 ≤ a → l ≤ a+u → g+1 ≤ d+u →
      piece D (diff D r t) (switch J) k l (d-1-u) g = 0)
    (pass : Wide.Pass D.transpose t A (d-u-1) (a-u-2) (d-1+u) (a+u)) : False := by
  refine pass (by omega : h.val = d-1+u) top ?_ (cond.cross D r t).swap ?_
  · intro j k l z
    have := cap k l h j z
    unfold caps at this
    exact ⟨small h j k l z rfl,by omega,by omega⟩
  intro k l g hk hl hg
  have e := key_zero cond u k l (d-1-u) g hu (by omega) (by omega) (by omega) (by omega)
  rw [← key_swap D r t,show switch (switch J) = J from rfl,pieces,
    show D.transpose.transpose = D from rfl,zero _ _ _ (by omega) (by omega) (by omega),
    add_zero,piece_top _ _ top _ _ _ _ (by omega)] at e
  exact e

theorem col_finish (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (la : L < a) (ld : L < d)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (r : Fin (2*a+1)) (t : Fin (2*d)) (lt : T ≤ 5)
    (passes : ∀ u, 1 ≤ u → u ≤ C → u ≤ L → u+2 ≤ a →
      Wide.Pass D.transpose t (if u = 1 then a-1 else a-1+T-u) (d-u-1) (a-u-2) (d-1+u) (a+u)) :
    Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  by_contra ne
  obtain ⟨B,bn,ba,bs,bc⟩ := shift_rows D hx hu r t J ne alt cond
  have src : ∀ k l i j, switch B k l i j ≠ 0 → Source (switch J) k l i j :=
    fun k l i j => bs i j k l
  have cap := first (flip_start s) src
  have lim' : Limits d a T C (switch J) := fun k l i j nz => (lim i j k l nz).symm
  have cc : SumCaps a d L (switch B) := by
    intro k l i j z
    have := cap.1 i j k l z
    unfold caps at this ⊢
    omega
  have early (i j k l) (nz : B i j k l ≠ 0) : i.val ≤ d := by
    obtain ⟨h,top⟩ := peak bn
    have ge := top.top i j k l nz
    by_contra bad
    obtain ⟨y,v,w,z⟩ := top.nz
    have e := cc v w h y z
    have := fall (flip_start s) lim' src v w h y z
    unfold caps at e
    let u := h.val+1-d
    have ht : 2 ≤ u := by unfold u;omega
    have eq : h.val+1 = d+u := by unfold u;omega
    have pass : Wide.Pass D.transpose t (if u = 1 then a-1 else a-1+T-u)
        (d-u-1) (a-u-2) (d-1+u) (a+u) := passes u (by omega) (by omega) (by omega) (by omega)
    rw [if_neg (by omega : u ≠ 1)] at pass
    refine kill_col bc cc top eq (by omega) (by omega) (by omega) ?_ ?_ pass
    · intro i j k l z eq'
      subst i
      have := fall (flip_start s) lim' src k l h j z
      omega
    refine d_piece D r t B ha hd ld (by omega) hx hu bc cc ?_
    intro i j k l z
    have := top.top i j k l z
    have := fall (flip_start s) lim' src k l i j z
    have := cap.2 k l i j z
    omega
  obtain ⟨U,un,ua,us,uc⟩ := shift_cols D hx hu r t B bn ba bc
  have src' : ∀ k l i j, switch U k l i j ≠ 0 → Source (switch (switch B)) i j k l :=
    fun k l i j => us i j k l
  have ucaps : SumCaps a d L (switch U) := by
    intro k l i j z
    have := second cap src' i j k l z
    unfold caps at this ⊢
    omega
  have low (i j k l) (z : U i j k l ≠ 0) : i.val+(k.val+1-a) ≤ d := by
    obtain ⟨p,q,nz,b,e⟩ := source_bound cap src' k l i j z
    have := early p q k l nz
    omega
  apply un
  refine column_terminal D hx hu ha hd la ld ho adj r t U ua ⟨ucaps,?_⟩ uc
  intro i j k l z
  refine ⟨?_,low i j k l z⟩
  by_contra bad
  obtain ⟨h,top⟩ := peak un
  have ge := top.top i j k l z
  obtain ⟨y,v,w,z⟩ := top.nz
  have e := ucaps v w h y z
  have := low h y v w z
  obtain ⟨p,q,nz',b,le⟩ := source_bound cap src' v w h y z
  have := fall (flip_start s) lim' src v w p q nz'
  unfold caps at e
  have pass : Wide.Pass D.transpose t (a-1) (d-1-1) (a-1-2) (d-1+1) (a+1) :=
    passes 1 (by omega) (by omega) (by omega) (by omega)
  refine kill_col uc ucaps top (by omega) (by omega) (by omega) (by omega) ?_ ?_ pass
  · intro i j k l z eq'
    subst i
    have := low h j k l z
    omega
  refine d_piece D r t U ha hd ld (by omega) hx hu uc ucaps ?_
  intro i j k l z
  have := low i j k l z
  omega

#print axioms col_finish
end
end Harborth.EvenStage.Cluster
