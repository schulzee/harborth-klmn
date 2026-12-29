import BundleAllTerminal

/-! The first translation reduces the inner power by the excess on
the bundle axis. After a second translation the roles are exchanged. -/
namespace Harborth.EvenStage.BundleAll
open OrderOne.Shift Harborth.PoleCoefficients
noncomputable section
variable {K : Type} [Field K] {m n r s N a d T A L t : ℕ}

def Start (a d L : ℕ) (J : Array4 K m n) :=
  ∀ i j k l, J i j k l ≠ 0 →
    orig a d L ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1)

def First (a d L : ℕ) (J : Array4 K m n) :=
  SumCaps a d L (switch J) ∧ ∀ i j k l, J i j k l ≠ 0 →
    i.val+1 ≤ d+k.val ∧ i.val+(k.val+1-a)+1 ≤ d+min L (a-2)

theorem first {J B : Array4 K m n} (cap : Start a d L J)
    (src : ∀ i j k l, B i j k l ≠ 0 → Source J i j k l) : First a d L B := by
  have f (i j k l) (z : B i j k l ≠ 0) :
      caps L ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1) ∧
      i.val+1 ≤ d+k.val ∧ i.val+(k.val+1-a)+1 ≤ d+min L (a-2) := by
    obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=k.val+1-a) (src i j k l z) (by
      rintro u ⟨p,q,e,_,ne⟩
      have := cap p q k l ne
      unfold orig at this
      omega)
    have := cap p q k l ne
    unfold orig caps at this
    unfold caps
    omega
  exact ⟨fun k l i j z => (f i j k l z).1,fun i j k l z => (f i j k l z).2⟩

theorem source_bound {J B : Array4 K m n} (cap : First a d L J)
    (src : ∀ i j k l, B i j k l ≠ 0 → Source (switch J) k l i j) (i j k l)
    (z : B i j k l ≠ 0) :
    ∃ p q, J i j p q ≠ 0 ∧ k.val+(i.val+1-d) ≤ p.val ∧ l.val ≤ q.val := by
  obtain ⟨_,⟨p,q,eq,le,ne⟩,high⟩ := SliceHit.extract (t:=i.val+1-d) (src i j k l z) (by
    rintro u ⟨p,q,e,_,ne⟩
    have := cap.2 i j p q ne
    omega)
  exact ⟨p,q,ne,by omega,le⟩

theorem second {J B : Array4 K m n} (cap : First a d L J)
    (src : ∀ i j k l, B i j k l ≠ 0 → Source (switch J) k l i j) :
    SumCaps a d L (switch B) := by
  intro k l i j z
  obtain ⟨p,q,ne,h,e⟩ := source_bound cap src i j k l z
  have := cap.1 p q i j ne
  unfold caps at this ⊢
  omega

theorem remove {D : Data K r s} (U : Bundle D N) {J : Array4 K m n}
    (cr : Crossing D (switch J)) (cap : SumCaps a d L (switch J)) (la : L < a)
    (count : 3*a+min L (d-2) ≤ 2*N) (side : A+a+d+1 ≤ U.sides.size+a+t)
    (small : ∀ i j k l, J i j k l ≠ 0 → a+t ≤ k.val+1 → i.val ≤ A) :
    ∀ i j k l, J i j k l ≠ 0 → k.val+1 < a+t := by
  intro i j k l nz
  obtain ⟨h,p⟩ := peak (switch_ne (show J ≠ 0 from fun e => nz (by rw [e];rfl)))
  have top := p.top k l i j nz
  by_contra! bad
  have z := obstruction U cr (sum_bounds cap).1 (by omega) count p (A:=A)
    (fun w u v ne => small u v h w ne (by omega))
  omega

theorem row_end {D : Data K r s} (U : Bundle D N) {J B : Array4 K m n}
    (cr : Crossing D (switch J)) (cap : First a d L J)
    (src : ∀ i j k l, B i j k l ≠ 0 → Source (switch J) k l i j)
    (br : Crossing D (switch B)) (alt : Alt4 B)
    (la : L < a) (hd : 2 ≤ d) (lc : min L (a-2) ≤ 4)
    (count : 3*a+min L (d-2) ≤ 2*N) (side : 2*d ≤ U.sides.size+2) :
    EndCaps a d L B := by
  have early := remove U cr cap.1 la count (A:=d) (t:=3) (by omega)
    (fun i j k l ne le => by have := cap.2 i j k l ne;omega)
  have cc := second cap src
  have late := remove U br cc la count (A:=d-1) (t:=2) (by omega) (by
    intro i j k l z h
    obtain ⟨p,q,ne,b,e⟩ := source_bound cap src i j k l z
    have := early i j p q ne
    omega)
  intro i j k l z
  have h := cc k l i j z
  have a1 := late i j k l z
  have a2 := late j i l k (by rwa [alt.1 j i l k])
  obtain ⟨p,q,ne,b,e⟩ := source_bound cap src i j k l z
  have := cap.2 i j p q ne
  have := early i j p q ne
  unfold caps at h
  unfold Allowed Harborth.PoleCoefficients.Fits
  omega

#print axioms row_end
end
end Harborth.EvenStage.BundleAll
