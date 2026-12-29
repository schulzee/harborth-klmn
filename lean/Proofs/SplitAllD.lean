import SplitAllSquare
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid.Vertical
open OrderOne.Shift BundleAll
noncomputable section
variable {a d m n L c : ℕ}
set_option maxHeartbeats 2400000

lemma piece_v {K : Type} [Field K] (D : Data K (2*a+1) (2*d)) (A : Array4 K m n)
    (G : Harborth.EvenScalar.Grid K (2*d) (2*a+1)) (hs : G.s = D.u) (hu : G.u = D.x)
    (T : Fin (2*a+1) → Fin (2*d) → Fin (2*d) → K) (f g k l : ℕ) :
    piece D T (switch A) k l f g =
      Harborth.EvenScalar.Grid.Vertical.bracket G (fun p q j => T j p q) (momentStrip D (switch A) k) f l g := by
  simp only [piece,Harborth.EvenScalar.Grid.localTest,Harborth.EvenScalar.Grid.tested,
    Harborth.EvenScalar.Grid.Vertical.bracket,Harborth.EvenScalar.Grid.H,Harborth.EvenScalar.Grid.wt,hs,hu,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem d_piece (D : Harborth.PoleCoefficients.Odd a d)
    (r : Fin (2*a+1)) (t : Fin (2*d)) (A : Array4 (Joint (2*a+1) (2*d)) m n)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ld : L < d) (hc : 1 ≤ c)
    (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (cond : Conditions D r t L (value A)) (cap : SumCaps a d L (switch A))
    (low : ∀ i j k l, A i j k l ≠ 0 → i.val+1 ≤ d+c ∧
      (c = 1 → i.val+(k.val+1-a) ≤ d) ∧
      (2 ≤ c → k.val+1 ≤ a+i.val ∧ k.val+(i.val+1-d)+1 ≤ a+5))
    (k l g : ℕ) (hk : k+c+2 ≤ a) (hl : l ≤ a+c) (hg : g+1 ≤ d+c) :
    piece D (diff D r t) (switch A) k l (d-1-c) g = 0 := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  by_cases nz : A = 0
  · simp [nz,switch,piece,momentStrip,OrderOne.Shift.val,Harborth.EvenScalar.Grid.localTest,
      Harborth.EvenScalar.Grid.tested]
  obtain ⟨h,ph⟩ := peak (switch_ne nz)
  obtain ⟨w,i,j,z⟩ := ph.nz
  have e := cap h w i j z
  unfold caps at e
  by_cases high : k+h.val+2 < 2*a+1
  · exact piece_zero _ _ ph _ _ _ _ high
  obtain ⟨p,pp⟩ := peak nz
  obtain ⟨q,u,v,y⟩ := pp.nz
  have le := (low p q u v y).1
  let G : Harborth.EvenScalar.Grid (Joint (2*a+1) (2*d)) (2*d) (2*a+1) :=
    ⟨D.u,D.x,D.hu,D.hx,by omega,by omega⟩
  have ind : Harborth.EvenScalar.Grid.Vertical.Independent G := by
    intro v w
    obtain ⟨δ,e⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases w v)
    refine ⟨δ,fun j => ?_,fun j => ?_⟩
    · simp [G,hu,EvenStage.cols,e]
    · simp [G,hx,EvenStage.rows,e]
  let φ := fun p q j => diff D r t j p q
  have bin : Binary φ := by
    intro b w x
    simp only [φ,diff,CharTwo.sub_eq_add,CharTwo.add_sq,Data.matrix]
    split_ifs <;> simp
  rw [piece_v D A G rfl rfl]
  let o := if c = 1 then 0 else 2
  have cases : (c = 1 ∧ o = 0) ∨ (2 ≤ c ∧ o = 2) := by unfold o;split <;> omega
  obtain ⟨P,box,eq⟩ := mom_cap (t:=o+o) (a:=d-2-c) (b:=a-3-c) (c:=d-4-c) D (switch A) k (by
    intro k' l' i' j' nz big
    have := low i' j' k' l' nz
    have z := cap k' l' i' j' nz
    unfold caps at z
    omega)
  have sq (b h : ℕ) (hb : b ≤ c) (hh : h ≤ c+1) :
      Square G φ (times (up _ o P) b h) := by
    apply root_square (t:=o) (b:=b) (h:=h) G φ box
    intro x y z ex ey ez
    change Harborth.EvenScalar.Grid.Vertical.bracket G φ (up _ (o+o) P) x y z = 0
    rw [eq,← piece_v D A G rfl rfl (diff D r t)]
    have h := key_zero cond (c+1) k y x z (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← key_swap D r t,show switch (switch A) = A from rfl,pieces,
      piece_zero _ _ pp _ _ _ _ (by omega),zero_add] at h
    exact h
  have res := shift_bracket G φ ind bin (sq (l-a) (g-(d-1)) (by omega) (by omega))
    (sq _ _ (by omega) (by omega)) (k:=d-1-c+o) (m:=min l a) (l:=min g (d-1))
    (by omega) (by omega) (by omega)
  rw [show min g (d-1)+(g-(d-1)) = g by omega,show min l a+(l-a) = l by omega] at res
  rw [← eq]
  exact (up_br (t:=o) G φ P (d-1-c) l g).trans res

#print axioms d_piece
end
end Harborth.EvenStage.Cluster
