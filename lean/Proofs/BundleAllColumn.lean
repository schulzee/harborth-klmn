import BundleAllRow

/-! Card 160, §4(b), both strip tests and reduction to the column
terminal lemma of #129 §5.2. -/
namespace Harborth.EvenStage.BundleAll
open Harborth.PoleCoefficients (Odd)
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n r s N a d L : ℕ}

def EndCols (a d L : ℕ) (J : Array4 K m n) :=
  SumCaps a d L (switch J) ∧ ∀ i j k l, J i j k l ≠ 0 →
    i.val < d ∧ i.val+(k.val+1-a) ≤ d

lemma flip_start {J : Array4 K m n} (h : Start a d L J) : Start d a L (switch J) := by
  intro k l i j z
  have := h i j k l z
  unfold orig caps at this ⊢
  omega

theorem column_end {D : Data K r s} (V : Bundle D.transpose N) {J B : Array4 K m n}
    (cr : Crossing D (switch J)) (cap : First d a L (switch J))
    (src : ∀ i j k l, B i j k l ≠ 0 → Source J i j k l)
    (br : Crossing D (switch B)) (ld : L < d) (ha : 3 ≤ a)
    (count : 3*d+min L (a-2) ≤ 2*N)
    (side : 2*a+(min L (d-2)-3) ≤ V.sides.size+1) : EndCols a d L B := by
  have early := remove V cr.swap cap.1 ld count (A:=a+min L (d-2)-3) (t:=2) (by omega)
    (fun k l i j ne le => by have := cap.2 k l i j ne;omega)
  have src' : ∀ k l i j, switch B k l i j ≠ 0 → Source (switch (switch J)) i j k l :=
    fun k l i j => src i j k l
  have cc := second cap src'
  have low (i j k l) (z : B i j k l ≠ 0) : i.val+(k.val+1-a) ≤ d := by
    obtain ⟨p,q,ne,b,e⟩ := source_bound cap src' k l i j z
    have := early k l p q ne
    omega
  have late := remove V br.swap cc ld count (A:=a-1) (t:=1) (by omega) (by
    intro k l i j z h
    have := low i j k l z
    omega)
  constructor
  · intro k l i j z
    have := cc i j k l z
    unfold caps at this ⊢
    omega
  intro i j k l z
  have := late k l i j z
  exact ⟨by omega,low _ _ _ _ z⟩

def ColumnTerminal (D : Odd a d) (L : ℕ) : Prop :=
  ∀ (r : Fin (2*a+1)) (t : Fin (2*d)) {m n : ℕ} (B : Array4 (Joint (2*a+1) (2*d)) m n),
    Alt4 B → EndCols a d L B → Conditions D r t L (value B) → B = 0

theorem column_reduction (D : Odd a d) (hx : D.x = EvenStage.rows _ _) (hu : D.u = EvenStage.cols _ _)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (pos : 0 < L) (ld : L < d)
    (ho : orthogonal D.matrix)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (V : Bundle D.transpose N) (count : 3*d+min L (a-2) ≤ 2*N)
    (side : 2*a+(min L (d-2)-3) ≤ V.sides.size+1)
    (terminal : ColumnTerminal D L) : (D.along P).space a d L 1 = ⊥ := by
  let := charP_genField_zmod2 (2*a+1+2*d)
  let r : Fin (2*a+1) := 0
  let t : Fin (2*d) := ⟨0,by omega⟩
  cases L with
  | zero => omega
  | succ o =>
    apply eq_bot_iff.mpr
    intro J h
    change J = 0
    by_contra nz
    have mem : J ∈ (D.along (root r t)).space a d (o+1) 1 := by
      rw [Data.along,Data.space_path 1 D ho (path_root r t) hp]
      exact h
    have ne : Original.expand J ≠ 0 := by
      intro z;apply nz; funext i;rw [← Original.extractAtom J i,z]; rfl
    obtain ⟨B,bn,ba,bs,bc⟩ := shift_rows D hx hu r t _ ne (Original.expanded_alt J)
      (conditions_of_mem D r t mem)
    have cap := first (B:=switch B) (flip_start (a:=a) (d:=d) (L:=o+1) (Original.support J))
      (fun k l i j => bs i j k l)
    obtain ⟨C,cn,ca,cs,cc⟩ := shift_cols D hx hu r t B bn ba bc
    have close := column_end V (bc.cross D r t) cap cs (cc.cross D r t) ld ha count side
    exact cn (terminal r t C ca close cc)

#print axioms column_end
#print axioms column_reduction
end
end Harborth.EvenStage.BundleAll
