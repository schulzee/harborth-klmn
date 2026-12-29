import SplitAllStage
namespace Harborth.EvenStage.Cluster.Stage
open Harborth.Paper1 Harborth.Paper2 Harborth.SplitAll OrderOne.Shift BundleAll
open Harborth.PoleCoefficients (Odd)
noncomputable section
variable {K : Type} [Field K] {a d L C T m n A u : ℕ}
set_option maxHeartbeats 3500000

variable {D : Data K (2*a+1) (2*d)} {r : Fin (2*a+1)} {t : Fin (2*d)}
  {J : Array4 K m n}

variable [CharP K 2]
theorem move_row (cond : Conditions D r t L (value J)) (s : Start a d L J)
    (lim : Limits a d C T J) (ht : 2 ≤ T) (htd : T+2 ≤ d) (hta : T < a)
    (hl : T ≤ L) (legal : C ≤ T)
    (pass : Pass (switch J) D r (d-1+C) (a-T-1) (d-T-2) (a-1+T) (d-1+T) T) :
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
    (hl : C ≤ L) (legal : T ≤ C+1)
    (pass : Pass J D.transpose t (a-1+T) (d-C-1) (a-C-2) (d-1+C) (a+C) C) :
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

lemma kill_row {D : Data K (2*a+1) (2*d)}
    {r : Fin (2*a+1)} {t : Fin (2*d)} {J : Array4 K m n} {h : I n}
    (cond : Conditions D r t L (value J)) (cap : SumCaps a d L (switch J))
    (top : Peak (switch J) h) (eq : h.val+1 = a+u) (hu : u ≤ L) (ha : u < a)
    (hd : u+2 ≤ d) (small : ∀ i j k l, J i j k l ≠ 0 → k = h → i.val ≤ A)
    (zero : ∀ f g l, f+u+2 ≤ d → g+1 ≤ d+u → l ≤ a+u →
      piece D.transpose (diff D.transpose t r) J f g (a-u) l = 0)
    (pass : Pass (switch J) D r A (a-u-1) (d-u-2) (a-1+u) (d-1+u) 0) : False := by
  refine pass (by omega : h.val = a-1+u) top ?_ (by intros; omega) (cond.cross D r t) ?_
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
      ∀ {m n} {X : Array4 _ m n}, AtRow D r t L C T u X → Pass X D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u) 0) :
    Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  have origin : Initial D r t L C T J := ⟨alt,cond,s,lim⟩
  by_contra ne
  obtain ⟨B,bn,ba,bs,bc⟩ := shift_cols D hx hu r t J ne alt cond
  have cap := first s bs
  have fst : Shifted D r t false L (Initial D r t L C T) B :=
    ⟨ba,bc,J,origin,bs⟩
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
    have bearly : AtRow D r t L C T u (switch B) := by
      unfold AtRow
      simp only [if_neg (by omega : u ≠ 2)]
      exact fst
    have pass : Pass (switch B) D r (if u = 2 then d-1 else d-1+C-u) (a-u-1) (d-u-2) (a-1+u) (d-1+u) 0 := passes u (by omega) (by omega) (by omega) (by omega) bearly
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
  have blate : AtRow D r t L C T 2 (switch U) := by
    unfold AtRow
    simp only
    refine ⟨ua,uc,B,⟨fst,?_⟩,us⟩
    intro i j k l z
    have := early i j k l z
    have := fall s lim bs i j k l z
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
    have pass : Pass (switch U) D r (if (2:ℕ) = 2 then d-1 else d-1+C-2) (a-2-1) (d-2-2) (a-1+2) (d-1+2) 0 := passes 2 (by omega) (by omega) (by omega) (by omega) blate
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

lemma kill_col {D : Data K (2*a+1) (2*d)}
    {r : Fin (2*a+1)} {t : Fin (2*d)} {J : Array4 K m n} {h : I m}
    (cond : Conditions D r t L (value J)) (cap : SumCaps a d L (switch J))
    (top : Peak J h) (eq : h.val+1 = d+u) (hu : u ≤ L) (ha : u+2 ≤ a)
    (hd : u < d) (small : ∀ i j k l, J i j k l ≠ 0 → i = h → k.val ≤ A)
    (zero : ∀ k l g, k+u+2 ≤ a → l ≤ a+u → g+1 ≤ d+u →
      piece D (diff D r t) (switch J) k l (d-1-u) g = 0)
    (pass : Pass J D.transpose t A (d-u-1) (a-u-2) (d-1+u) (a+u) 0) : False := by
  refine pass (by omega : h.val = d-1+u) top ?_ (by intros; omega) (cond.cross D r t).swap ?_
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
      ∀ {m n} {X : Array4 _ m n}, AtCol D r t L C T u X → Pass X D.transpose t (if u = 1 then a-1 else a-1+T-u) (d-u-1) (a-u-2) (d-1+u) (a+u) 0) :
    Finish D r t L C T := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  intro m n J alt cond s lim
  have origin : Initial D r t L C T J := ⟨alt,cond,s,lim⟩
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
  have fst : Shifted D r t true L (Initial D r t L C T) B :=
    ⟨ba,bc,J,origin,bs⟩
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
    have bearly : AtCol D r t L C T u B := by
      unfold AtCol
      simp only [if_neg (by omega : u ≠ 1)]
      exact fst
    have pass : Pass B D.transpose t (if u = 1 then a-1 else a-1+T-u)
        (d-u-1) (a-u-2) (d-1+u) (a+u) 0 := passes u (by omega) (by omega) (by omega) (by omega) bearly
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
  have blate : AtCol D r t L C T 1 U := by
    unfold AtCol
    simp only
    refine ⟨ua,uc,B,⟨fst,?_⟩,us⟩
    intro i j k l z
    have := early i j k l z
    have := fall (flip_start s) lim' src k l i j z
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
  have pass : Pass U D.transpose t (a-1) (d-1-1) (a-1-2) (d-1+1) (a+1) 0 :=
    passes 1 (by omega) (by omega) (by omega) (by omega) blate
  refine kill_col uc ucaps top (by omega) (by omega) (by omega) (by omega) ?_ ?_ pass
  · intro i j k l z eq'
    subst i
    have := low h j k l z
    omega
  refine d_piece D r t U ha hd ld (by omega) hx hu uc ucaps ?_
  intro i j k l z
  have := low i j k l z
  omega


#print axioms row_finish
#print axioms col_finish
end
end Harborth.EvenStage.Cluster.Stage
