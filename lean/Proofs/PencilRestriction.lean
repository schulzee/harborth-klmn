import PencilAlt

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ} (L : Nodes K l m n)

def cap (a b c : ℕ) : V l m n → ℕ
  | .inl _ => b+c+1
  | .inr (.inl _) => a+c+1
  | .inr (.inr _) => a+b+1

def restrict (a b c : ℕ) (v : V l m n) : Restriction K (h a b c) (cap a b c v) :=
  match v with
  | .inl i => ⟨fun q => (monIdx a b c q).val.1,fun q => L.s i ^ s (monIdx a b c q)⟩
  | .inr (.inl j) => ⟨fun q => (monIdx a b c q).val.2,fun q => L.t j ^ r (monIdx a b c q)⟩
  | .inr (.inr k) =>
    ⟨fun q => ⟨r (monIdx a b c q) + s (monIdx a b c q) - c,by
      have e : r (monIdx a b c q) + s (monIdx a b c q) ≤ a+b+c := (monIdx a b c q).property.2
      change _ < a+b+1; omega⟩,
      fun q => L.w k ^ s (monIdx a b c q)⟩

def arg (v : V l m n) (e : Edge l m n) :=
  match v with
  | .inr (.inl _) => (point L e).2
  | _ => (point L e).1

def rho (c : ℕ) (v : V l m n) (e : Edge l m n) : K :=
  match v with
  | .inr (.inr _) => (point L e).1 ^ c
  | _ => 1

def localVec (a b c : ℕ) (v : V l m n) (e : Edge l m n) :=
  fun d : Fin (cap a b c v) => rho L c v e * arg L v e ^ d.val

def row (a b c : ℕ) (e : Edge l m n) (i : Fin (h a b c)) :=
  ev L (monIdx a b c i) e

def incident (v : V l m n) (e : Edge l m n) := v = (ends e).1 ∨ v = (ends e).2

lemma radial (u : Mon a b c) (k : Fin n) (p) :
    ev L u (starC k p) = L.w k ^ s u *
      ((nodeC L k p)^c * nodeC L k p ^ (r u+s u-c)) := by
  rw [atC,← pow_add,Nat.add_sub_of_le u.property.1]

lemma normalized (a b c : ℕ) (v : V l m n) (e) (he : incident v e) :
    row L a b c e =
      fun i => (restrict L a b c v).factor i * localVec L a b c v e ((restrict L a b c v).idx i) := by
  funext q
  rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩) <;> rcases he with rfl|rfl
  · simpa [row,ends,restrict,localVec,rho,arg,starA,nodeA,point,r] using
      atA L (monIdx a b c q) i (.inl j)
  · simpa [row,ends,restrict,localVec,rho,arg,starB,nodeB,point,s] using
      atB L (monIdx a b c q) j (.inl i)
  · simpa [row,ends,restrict,localVec,rho,arg,starB,nodeB,point,s] using
      atB L (monIdx a b c q) j (.inr k)
  · exact radial L (monIdx a b c q) k (.inr j)
  · exact radial L (monIdx a b c q) k (.inl i)
  · simpa [row,ends,restrict,localVec,rho,arg,starA,nodeA,point,r] using
      atA L (monIdx a b c q) i (.inr k)

abbrev Local (a b c l m n : ℕ) := Σ v : V l m n, AltIndex (cap a b c v)

lemma local_card (a b c l m n : ℕ) :
    Fintype.card (Local a b c l m n) = U a b c l m n := by
  unfold Local
  rw [Fintype.card_sigma]
  simp_rw [altCard]
  simp [Fintype.sum_sum_type,cap,U,add_assoc]

def localIdx (a b c l m n : ℕ) : Local a b c l m n ≃ Fin (U a b c l m n) :=
  Fintype.equivFinOfCardEq (local_card a b c l m n)

def pack (a b c : ℕ) (f : AltIndex (h a b c) → K) (j : Local a b c l m n) :=
  resAlt (restrict L a b c j.1) f j.2

def restrictAll (a b c : ℕ) :
    (AltIndex (h a b c) → K) →ₗ[K] Vec K (U a b c l m n) where
  toFun f i := pack L a b c f ((localIdx a b c l m n).symm i)
  map_add' := by intros; funext i; simp [pack]
  map_smul' := by intros; funext i; simp [pack]

def branch (a b c : ℕ) (f : Vec K (U a b c l m n)) (v : V l m n) :=
  fun j : AltIndex (cap a b c v) => f (localIdx a b c l m n ⟨v,j⟩)

lemma branch_res (a b c : ℕ) (f : AltIndex (h a b c) → K) (v : V l m n) :
    branch a b c (restrictAll L a b c f) v = resAlt (restrict L a b c v) f := by
  funext i
  simp only [branch,restrictAll,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  rfl

def atStar (a b c : ℕ) (f : Vec K (U a b c l m n)) (v : V l m n) (e d : Edge l m n) :=
  pairing (hollow K _ (branch a b c f v)) (localVec L a b c v e) (localVec L a b c v d)

def atPair (a b c : ℕ) (f : AltIndex (h a b c) → K) (e d : Edge l m n) :=
  pairing (hollow K _ f) (row L a b c e) (row L a b c d)

theorem restriction_eval [CharP K 2] (a b c : ℕ) (f : AltIndex (h a b c) → K)
    {v : V l m n} {e d} (he : incident v e) (hd : incident v d) :
    atStar L a b c (restrictAll L a b c f) v e d = atPair L a b c f e d := by
  rw [atStar,branch_res,resAlt_eq,atPair,normalized L _ _ _ _ _ he,normalized L _ _ _ _ _ hd]
#print axioms restriction_eval
#print axioms local_card
end
end Harborth.BasePaper.Pencil
