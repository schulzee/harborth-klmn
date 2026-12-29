import BundleAllMax

/-! Theorem 5 on the translated support. The axis order of J is
(s,Y,u,v). No key, alternation, or independence of nodes is needed. -/
namespace Harborth.EvenStage.BundleAll
open OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n r s N M a d L : ℕ}

def SumCaps (a d L : ℕ) (J : Array4 K m n) : Prop :=
  ∀ i j k l, J i j k l ≠ 0 →
    caps L ((k.val:ℤ)-d+1) ((i.val:ℤ)-a+1) ((l.val:ℤ)-d+1) ((j.val:ℤ)-a+1)

def Translated (a d L : ℕ) (J : Array4 K m n) : Prop :=
  ∀ i j k l, J i j k l ≠ 0 →
    colFirst L ((k.val:ℤ)-d+1) ((i.val:ℤ)-a+1) ((l.val:ℤ)-d+1) ((j.val:ℤ)-a+1)

lemma sum_bounds {J : Array4 K m n} (cap : SumCaps a d L J) :
    Bound a d (min L (d-2)) J ∧ Bound d a (min L (a-2)) (switch J) := by
  constructor
  · intro i j k l nz
    have z := cap _ _ _ _ nz
    unfold caps at z
    omega
  intro k l i j nz
  have z := cap i j k l nz
  unfold caps at z
  omega

lemma translated_bounds {J : Array4 K m n} (cap : Translated a d L J) :
    Bound a d (min L (d-2)) J ∧ Bound d a (min L (a-2)) (switch J) := by
  apply sum_bounds
  intro i j k l nz
  have z := (cap _ _ _ _ nz).1
  unfold caps at z ⊢
  omega

lemma inner {J : Array4 K m n} (cap : Translated a d L J)
    (i j k l) (nz : J i j k l ≠ 0) :
    2*k.val+i.val+3 ≤ 2*d+a+L := by
  have z := cap _ _ _ _ nz
  simp only [colFirst,rowFirst,translated,caps] at z
  omega

theorem rows {D : Data K r s} (U : Bundle D N) {J : Array4 K m n} (cross : Crossing D J)
    (cap : Translated a d L J) (la : L < a) (count : 3*a+min L (d-2) ≤ 2*N)
    (t : ℕ) (side : 2*d+(L-t)/2 ≤ U.sides.size+t) :
    ∀ i j k l, a+t ≤ i.val+1 → J i j k l = 0 := by
  intro i j k l hi
  by_contra nz
  obtain ⟨h,p⟩ := peak (show J ≠ 0 from fun e => nz (by rw [e];rfl))
  have top := p.top i j k l nz
  have b := (translated_bounds cap).1
  have hd := (translated_bounds cap).2 k l i j nz
  have z := obstruction U cross b (by omega) count p (A:=d-1+(L-t)/2) (by
    intro w u v ne
    have := inner cap h w u v ne
    have := b _ _ _ _ ne
    omega)
  omega

theorem cols {D : Data K r s} (V : Bundle D.transpose M) {J : Array4 K m n}
    (cross : Crossing D J) (cap : Translated a d L J) (ld : L < d)
    (count : 3*d+min L (a-2) ≤ 2*M)
    (c : ℕ) (side : L+2*a ≤ V.sides.size+3*c) :
    ∀ i j k l, d+c ≤ k.val+1 → J i j k l = 0 := by
  intro i j k l hk
  by_contra nz
  obtain ⟨h,p⟩ := peak (switch_ne (show J ≠ 0 from fun e => nz (by rw [e];rfl)))
  have top := p.top k l i j nz
  have b := (translated_bounds cap).2
  have hi := inner cap i j k l nz
  have z := obstruction V cross.swap b (by omega) count p (A:=a+L-1-2*c) (by
    intro w u v ne
    have := inner cap u v h w ne
    omega)
  omega

theorem kernel {D : Data K r s} (U : Bundle D N) (V : Bundle D.transpose M)
    {J : Array4 K m n} (cross : Crossing D J) (cap : Translated a d L J)
    (la : L < a) (ld : L < d)
    (nr : 3*a+min L (d-2) ≤ 2*N) (nc : 3*d+min L (a-2) ≤ 2*M)
    (sides : (2*d ≤ U.sides.size ∧ 2*a ≤ V.sides.size+1) ∨
      (2*d ≤ U.sides.size+1 ∧ 2*a ≤ V.sides.size)) : J = 0 :=
  both U V cross (translated_bounds cap).1 (translated_bounds cap).2
    (by omega) (by omega) nr nc (by omega)

#print axioms rows
#print axioms cols
#print axioms kernel
end
end Harborth.EvenStage.BundleAll
