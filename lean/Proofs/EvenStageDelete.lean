import EvenStagePath
namespace Harborth.EvenStage
open Harborth.Paper1 Module
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m n a d L : ℕ}

def root (r : Fin m) (t : Fin n) : Pairing K m n :=
  fun p i => unit p t - unit r t + unit r i

theorem path_root (r : Fin m) (t : Fin n) : Path (root (K:=K) r t) := by
  constructor
  · exact ⟨fun p => unit p t - unit r t, fun i => unit r i, fun _ _ _ _ => rfl⟩
  intro p i
  have row (u : Fin m) (v : Fin n) (k : Fin m) :
      ∑ j, unit (K:=K) u v k j = if k = u then 1 else 0 := by
    by_cases h : k = u <;> simp [unit,h]
  have col (u : Fin m) (v : Fin n) (j : Fin n) :
      ∑ k, unit (K:=K) u v k j = if j = v then 1 else 0 := by
    by_cases h : j = v <;> simp [unit,h]
  constructor
  · intro k
    simp only [root,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,row]
    abel
  · intro j
    simp only [root,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,col]
    abel

theorem lift_root (B : Pairing K m n) (r : Fin m) (t : Fin n)
    (p : Fin m) (i : Fin n) (q : Fin m) (j : Fin n) :
    lift B (root r t) p i q j = B p t q j - B r t q j + B r i q j := by
  simp [lift,root,unit,add_mul,sub_mul,ite_mul,ite_and,Finset.sum_ite_irrel,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]

namespace Data

def matrix (D : Data K m n) : Pairing K m n :=
  fun p i q j => if D.bit p i q j then 1 else 0

def along (D : Data K m n) (P : Pairing K m n) :=
  D.replaceLift (EvenStage.lift D.matrix P)

theorem remove_root (D : Data K (m+1) n) (p : Fin (m+1)) (r : Fin m) (t : Fin n) :
    (D.along (root (p.succAbove r) t)).remove p = (D.remove p).along (root r t) := by
  have h :
      (fun i u j v => EvenStage.lift D.matrix (root (p.succAbove r) t)
        (p.succAbove i) u (p.succAbove j) v) =
      EvenStage.lift (D.remove p).matrix (root r t) := by
    funext i u j v
    rw [lift_root,lift_root]
    rfl
  unfold along remove replaceLift
  exact congrArg (fun l => { D.remove p with lift := l }) h

theorem extend_root (E : Type) [Field E] [Algebra K E]
    (D : Data K m n) (r : Fin m) (t : Fin n) :
    (D.extend E).along (root r t) = (D.along (root r t)).extend E := by
  have h : EvenStage.lift (D.extend E).matrix (root r t) =
      fun i u j v => algebraMap K E (EvenStage.lift D.matrix (root r t) i u j v) := by
    funext i u j v
    rw [lift_root,lift_root]
    simp only [matrix,extend,map_add,map_sub]
    have bit (b : Bool) : algebraMap K E (if b then 1 else 0) = if b then 1 else 0 := by
      cases b <;> simp
    simp only [bit]
    rfl
  exact congrArg (fun l => { D.extend E with lift := l }) h

/-- The row and column lists in the smaller grid need only have their
canonical embeddings in the larger field. No constraint on either lift. -/
structure Embedded (D : Data E m n) (S : Data K m n) : Prop where
  rows : D.x = algebraMap K E ∘ S.x
  cols : D.u = algebraMap K E ∘ S.u
  bits : D.bit = S.bit

lemma along_eq {D T : Data K m n} (x : D.x = T.x) (u : D.u = T.u) (b : D.bit = T.bit)
    (P : Pairing K m n) : D.along P = T.along P := by
  cases D; cases T
  simp only at x u b
  subst_vars
  rfl

/-- #202 Corollary D for arbitrary auxiliary paths and any removed row.
The standard B1 orthogonality assumption on the two pairings suffices. -/
theorem delete_any (ha : 0 < a) (hd : 0 < d) (L : ℕ)
    (D : Data E (2*a+1) (2*d)) (p : Fin (2*a+1)) (S : Data K (2*a) (2*d))
    (emb : Embedded (D.remove p) S)
    (ho : orthogonal D.matrix) (hs : orthogonal S.matrix)
    {P : Pairing E (2*a+1) (2*d)} (hp : Path P)
    {Q : Pairing K (2*a) (2*d)} (hq : Path Q) :
    finrank E ((D.along P).space a d L 1) ≤ finrank K ((S.along Q).space a d L 0) := by
  let r : Fin (2*a) := ⟨0, by omega⟩
  let t : Fin (2*d) := ⟨0, by omega⟩
  unfold along
  rw [space_path 1 D ho hp (path_root (p.succAbove r) t),
    space_path 0 S hs hq (path_root r t)]
  apply corollaryD_ext (D.along (root (p.succAbove r) t)) p L (S.along (root r t))
  rw [remove_root,← extend_root]
  exact along_eq emb.rows emb.cols emb.bits _

#print axioms path_root
#print axioms delete_any
end Data
end
end Harborth.EvenStage
