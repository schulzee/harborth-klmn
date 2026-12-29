import Even47PhiFree
import CountSpaceGraph

namespace Harborth.Even47
open Harborth.Paper2 Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {C K : Type} [Field K] [Algebra F K] [CharP K 2] {k : ℕ}

def four (R : C → C → A k → A k → F) (b i j : C) (p q : A k) :=
  R i j p q + R i b p q + R b j p q + R b b p q

/-- Only the incident-column and paired rectangle identities are needed. -/
structure Cells (k : ℕ) (C : Type) where
  R : C → C → A k → A k → F
  incident : ∀ i p q, p ≠ q → R i i p q + R i i q p = 1
  rect : ∀ b i j p q r, four R b i j p q + four R b i j p r +
    four R b i j r q + four R b i j r r = 0

namespace Cells
variable (D : Cells k C) (w : A k → K)
def block (i j : C) := phi w (fun p q => algebraMap F K (D.R i j p q))
def X (b j : C) := (D.block w b j).mulVecLin
def Y (b i : C) := (D.block w i b).mulVecLin + (D.block w b b).mulVecLin
def U (b j : C) := graph (D.X w b j)
def V (b i : C) := graph (D.Y w b i)

theorem decomp (hk : 2 ≤ k) (hw : Function.Injective w) (b i j : C) :
    D.X w b j - D.Y w b i = (D.block w i j).mulVecLin := by
  let r : A k := ⟨0,by omega⟩
  let t := four D.R b i j
  have h : D.block w i j + D.block w i b + D.block w b j + D.block w b b = 0 := by
    unfold block
    rw [← phi_add, ← phi_add, ← phi_add]
    convert phi_free hk hw (fun p => algebraMap F K (t p r))
      (fun q => algebraMap F K (t r q + t r r)) using 1
    congr 1
    funext p q
    simp only [Pi.add_apply, ← map_add]
    apply congrArg (algebraMap F K)
    change t p q = t p r + (t r q + t r r)
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add, ← add_assoc, ← add_assoc]
    exact D.rect b i j p q r
  have e : D.block w b j - (D.block w i b + D.block w b b) = D.block w i j := by
    rw [CharTwo.sub_eq_add, eq_comm, ← sub_eq_zero, CharTwo.sub_eq_add]
    convert h using 1
    abel
  rw [← e]
  ext v u
  simp [X,Y]

def tournament (i : C) : Tournament (A k) where
  adj p q := if p = q then 0 else D.R i i p q
  irrefl p := if_pos rfl
  complete p q h := by simp [h,Ne.symm h,D.incident i p q h]

theorem det (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (i : C) :
    (D.block w i i).det ≠ 0 := by
  have e : D.block w i i = phi w (fun p q => tourEntry (K := K) ((D.tournament i).adj p q)) := by
    ext a b
    simp only [block,phi,Matrix.of_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q
    · simp [h,CharTwo.add_self_eq_zero]
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (D.R i i p q) with e|e <;> simp [tournament,h,e,tourEntry]
  rw [e]
  exact phi_tournament hk hw _

#print axioms decomp
#print axioms det
end Cells
end
end Harborth.Even47
