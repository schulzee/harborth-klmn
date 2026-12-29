import Even47BandAssemble

/-! Identify each edge after cyclic relabeling with an old edge and a
strand. No pair can receive both an old crossing and an endpoint hit. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Cut Harborth.Even47.Copy
noncomputable section
variable {l m n t : ℕ}
abbrev Wire (l m n t : ℕ) := Edge (t*n) l m

def origin : Wire l m n t → Edge l m n
  | .inl (k,i) => oldStar (.inl i) (finProdFinEquiv.symm k).2
  | .inr (.inl ij) => .inl ij
  | .inr (.inr (j,k)) => oldStar (.inr j) (finProdFinEquiv.symm k).2

def tag : Wire l m n t → Option (Port l m × Fin t × Fin n)
  | .inl (k,i) => some (.inl i,finProdFinEquiv.symm k)
  | .inr (.inl _) => none
  | .inr (.inr (j,k)) => some (.inr j,finProdFinEquiv.symm k)

def extra (L : Fin n → Layout l m) (e f : Wire l m n t) : ℕ :=
  match tag e, tag f with
  | some (p,a,v),some (q,b,w) => if v = w then (L v).cell p q a b else 0
  | _,_ => 0

def fixed (ij : Fin l × Fin m) : Wire l m n t := .inr (.inl ij)
def branch (p : Port l m) (a : Fin t) (v : Fin n) : Wire l m n t := newStar p (clone a v)

lemma wires (e : Wire l m n t) :
    (∃ ij, e = fixed (n:=n) (t:=t) ij) ∨ ∃ p a v, e = branch (l:=l) (m:=m) (n:=n) (t:=t) p a v := by
  rcases e with ⟨k,i⟩|ij|⟨j,k⟩
  · obtain ⟨⟨a,v⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact .inr ⟨.inl i,a,v,rfl⟩
  · exact .inl ⟨ij,rfl⟩
  obtain ⟨⟨a,v⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact .inr ⟨.inr j,a,v,rfl⟩

@[simp] lemma origin_branch (p : Port l m) (a : Fin t) (v : Fin n) :
    origin (branch p a v) = oldStar p v := by
  cases p <;> simp [origin,branch,newStar,clone]

@[simp] lemma tag_branch (p : Port l m) (a : Fin t) (v : Fin n) :
    tag (branch p a v) = some (p,a,v) := by
  cases p <;> simp [tag,branch,newStar,clone]

@[simp] lemma origin_fixed (ij : Fin l × Fin m) :
    origin (fixed (n:=n) (t:=t) ij) = (Sum.inl ij : Edge l m n) := rfl

def forget : Upper.V (t*n) l m → Upper.V l m n
  | .inl k => .inr (.inr (finProdFinEquiv.symm k).2)
  | .inr (.inl i) => .inl i
  | .inr (.inr j) => .inr (.inl j)

theorem origin_ends (e : Wire l m n t) : Upper.ends (origin e) =
    (forget (Upper.ends e).1,forget (Upper.ends e).2) := by
  rcases e with ⟨k,i⟩|⟨i,j⟩|⟨j,k⟩ <;> rfl

theorem separate_origin {e f : Wire l m n t} (h : Separate (origin e) (origin f)) :
    Separate e f := by
  unfold Separate at *
  rw [origin_ends,origin_ends] at h
  exact ⟨fun a => h.1 (congrArg forget a),fun a => h.2.1 (congrArg forget a),
    fun a => h.2.2.1 (congrArg forget a),fun a => h.2.2.2 (congrArg forget a)⟩

@[simp] lemma tag_fixed (ij : Fin l × Fin m) : tag (fixed (n:=n) (t:=t) ij) = none := rfl
theorem extra_only {e f : Wire l m n t} {L : Fin n → Layout l m} (h : extra L e f ≠ 0) :
    Separate e f ∧ ¬ Separate (origin e) (origin f) := by
  classical
  rcases wires e with ⟨i,rfl⟩|⟨p,a,v,rfl⟩ <;> rcases wires f with ⟨j,rfl⟩|⟨q,b,w,rfl⟩ <;>
    simp [extra,Layout.cell] at h
  obtain ⟨rfl,h⟩ := h
  have ab : a ≠ b := by rintro rfl; simp [Layout.Hit] at h
  have pq : p ≠ q := by rintro rfl; simp [Layout.Hit] at h
  rw [origin_branch,origin_branch]
  cases p <;> cases q <;>
    simp [Separate,branch,newStar,oldStar,Upper.ends,clone,ab] at pq ⊢ <;> exact pq

theorem sparse (D : Drawing l m n) (L : Fin n → Layout l m) (e f : Wire l m n t) :
    score D (origin e) (origin f) = 0 ∨ extra L e f = 0 := by
  by_cases h : extra L e f = 0
  · exact .inr h
  exact .inl (if_neg fun k => (extra_only h).2 k.1)

theorem independent (D : Drawing l m n) (L : Fin n → Layout l m) (e f : Wire l m n t)
    (inc : ¬Separate e f) : score D (origin e) (origin f) + extra L e f = 0 := by
  have a : score D (origin e) (origin f) = 0 := if_neg fun h => inc (separate_origin h.1)
  have b : extra L e f = 0 := by_contra fun h => inc (extra_only h).1
  rw [a,b,Nat.zero_add]

theorem routes (D : Drawing l m n) (L : Fin n → Layout l m) (E : Drawing (t*n) l m)
    (h : ∀ e f : Wire l m n t, score E e f = score D (origin e) (origin f) + extra L e f) :
    Routes D E L := by
  constructor
  · intro i j
    simpa [extra,fixed,tag,origin,ab,bc] using h (fixed i) (fixed j)
  · intro i p a v
    simpa only [origin_fixed,origin_branch,show extra L (fixed i) (branch p a v) = 0 from rfl,
      Nat.add_zero] using! h (fixed i) (branch p a v)
  intro p q a b v w
  simpa only [origin_branch,extra,tag_branch] using! h (branch p a v) (branch q b w)

#print axioms sparse
#print axioms independent
#print axioms routes
end
end Harborth.Even47.Band
