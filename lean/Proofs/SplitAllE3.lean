import SplitAllSquare
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid.Odd
open OrderOne.Shift BundleAll
noncomputable section
variable {a d m n L u : ℕ}
set_option maxHeartbeats 1500000

theorem e3_piece (D : Harborth.PoleCoefficients.Odd a d)
    (r : Fin (2*a+1)) (t : Fin (2*d)) (A : Array4 (Joint (2*a+1) (2*d)) m n)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (_la : L < a) (_ld : L < d) (ht : 3 ≤ u) (htL : u ≤ L) (hta : u < a)
    (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (cond : Conditions D r t L (value A)) (cap : SumCaps a d L (switch A))
    (low : ∀ i j k l, A i j k l ≠ 0 → k.val+1 ≤ a+u ∧ i.val+1 ≤ d+k.val ∧ i.val+(k.val+1-a)+1 ≤ d+4)
    (f g l : ℕ) (hf : f+u+2 ≤ d) (hg : g+1 ≤ d+u) (hl : l ≤ a+u) :
    piece D.transpose (diff D.transpose t r) A f g (a-u) l = 0 := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  by_cases nz : A = 0
  · simp [nz,piece,momentStrip,OrderOne.Shift.val,Harborth.EvenScalar.Grid.localTest,
      Harborth.EvenScalar.Grid.tested]
  obtain ⟨i,pi⟩ := peak nz
  obtain ⟨j,k,w,z⟩ := pi.nz
  have e := cap k w i j z
  unfold caps at e

  have := low i j k w z
  by_cases high : f+i.val+2 < 2*d
  · exact piece_zero _ _ pi _ _ _ _ high
  have us : u = 3 := by omega
  subst u
  have hl4 : 4 ≤ L := by omega
  have ha6 : 6 ≤ a := by omega
  obtain ⟨q,pq⟩ := peak (switch_ne nz)
  obtain ⟨v,p,w',y⟩ := pq.nz
  have le := (low p w' q v y).1
  let G : Harborth.EvenScalar.Grid (Joint (2*a+1) (2*d)) (2*a+1) (2*d) :=
    ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩
  have ind : Harborth.EvenScalar.Grid.Odd.Independent G := by
    intro b w
    obtain ⟨δ,h⟩ := generic_velocity (n:=2*a+1+2*d) (Fin.addCases b w)
    refine ⟨δ,fun s => ?_,fun s => ?_⟩
    · simp [G,hx,EvenStage.rows,h]
    · simp [G,hu,EvenStage.cols,h]
  have bin : Binary (fun p q j => diff D.transpose t r j p q) := by
    intro b w x
    simp only [diff,CharTwo.sub_eq_add,CharTwo.add_sq,Data.matrix]
    split_ifs <;> simp
  rw [piece_eq D A G rfl rfl]
  obtain ⟨P,box,eq⟩ := mom_cap (t:=4) (a:=a-4) (b:=d-5) (c:=a-6) D.transpose A f (by
    intro i j k l nz big
    have := low i j k l nz
    have z := cap k l i j nz
    unfold caps at z
    omega)
  let φ := fun p q j => diff D.transpose t r j p q
  have sq (b h : ℕ) (hb : b ≤ 3) (hh : h ≤ 4) :
      Square G φ (times (up _ 2 P) b h) := by
    apply root_square (t:=2) (b:=b) (h:=h) G φ box
    intro x y z ex ey ez
    change Harborth.EvenScalar.Grid.Odd.bracket G φ (up _ 4 P) x y z = 0
    rw [eq,← piece_eq D A G rfl rfl (diff D.transpose t r)]
    have h := key_zero cond 4 x z f y hl4 (by omega) (by omega) (by omega) (by omega)
    rw [pieces,piece_zero _ _ pq _ _ _ _ (by omega),zero_add] at h
    exact h
  have res := shift_bracket G φ ind bin (sq (g-(d-1)) (l-a) (by omega) (by omega))
    (sq _ _ (by omega) (by omega)) (k:=a-3+2) (m:=min g (d-1)) (l:=min l a)
    (by omega) (by omega) (by omega)
  rw [show min g (d-1)+(g-(d-1)) = g by omega,show min l a+(l-a) = l by omega] at res
  rw [← eq]
  exact (up_br (t:=2) G φ P (a-3) g l).trans res
#print axioms e3_piece
end
end Harborth.EvenStage.Cluster
