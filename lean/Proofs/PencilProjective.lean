import PencilC
import TripChain

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Chain Harborth.MainConjecture
noncomputable section

def degree {l m n : ℕ} : V l m n → ℕ
  | .inl _ => m+n
  | .inr (.inl _) => l+n
  | .inr (.inr _) => l+m

/-- Local star lemma, only the consequences used by the rank argument. -/
structure StarRanks : Prop where
  sym : ∀ {l m n c C p q : ℕ} (D : TripArc.Stars l m n) (v : V l m n),
    c+C+1 = n → p+q = degree v → 0 < p → 0 < q → p ≤ q+1 → q ≤ p+1 →
    LocalSym (generic l m n) D c C p q v
  odd : ∀ {l m n c C q : ℕ} (D : TripArc.Stars l m n) (v : V l m n),
    c+C+1 = n → q+1+q = degree v → 0 < q → LocalOdd (generic l m n) D c C q v
  pairs : ∀ {l m n c C p : ℕ} (D : TripArc.Stars l m n) (i : Fin l),
    c+C+1 = n → p+p = m+n → 0 < p → LocalPairs (generic l m n) D c C p i

/-- Transports of Condition I to the actual projective matrices. For
one-odd and all-odd these include deletion of a vertex. -/
structure Transfer (I : Triple Prop) : Prop where
  symI : ∀ {x y z}, O x → E y → O z → I x y z → I z y x
  two : ∀ {a b c : ℕ}, I (2*a+1) (2*(c+1)) (2*b+1) →
    ∀ D, Joint (generic (2*a+1) (2*b+1) (2*(c+1))) D a b (c+1)
  oneP : ∀ {a b c : ℕ}, I (2*a+1) (2*(c+1)) (2*b+1) →
    ∀ D, Joint (generic (2*a+1) (2*(b+1)) (2*(c+1))) D a b (c+1)
  oneQ : ∀ {a b c : ℕ}, I (2*a+1) (2*(b+1)) (2*c+1) →
    ∀ D, Joint (generic (2*a+1) (2*(b+1)) (2*(c+1))) D a (b+1) c
  three : ∀ {a b c : ℕ}, 0 < c → I (2*a+1) (2*c) (2*b+1) →
    ∀ D, Joint (generic (2*a+1) (2*b+1) (2*c+1)) D a b c

def Spectral : Prop :=
  ∀ (a b c : ℕ), 0 < c → ∀ D, Faces (generic (2*a+1) (2*b+1) (2*c+1)) D a b c

theorem projective {I : Triple Prop} (T : Transfer I) (R : StarRanks) (S : Spectral) :
    TripArc.Projective I where
  symI := T.symI
  two := by
    intro a b c w g h
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*(c+1))
    let := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,continuousA _ g (T.two h) ?_ ?_⟩
    · intro D v
      apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro D v eq
      apply R.odd <;> rcases v with _|(_|_) <;> simp [cap,degree] at * <;> omega
  one := by
    rintro a b c w ⟨P,rfl⟩ h1 h2
    obtain ⟨D,hw⟩ := TripArc.stars P
    let thisIsChar := charTwo (2*a+1) (2*(b+1)) (2*(c+1))
    let := infinite (l:=2*a+1) (m:=2*(b+1)) (n:=2*(c+1)) (by omega)
    refine ⟨_,inferInstance,thisIsChar,dataB _ D hw (T.oneP h1 D) (T.oneQ h2 D) ?_ ?_ ?_⟩
    · intro v
      apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro j
      apply R.odd <;> (try simp [degree]) <;> omega
    · intro i
      apply R.pairs <;> omega
  three := by
    rintro a b c w hc ⟨P,rfl⟩ h
    obtain ⟨D,hw⟩ := TripArc.stars P
    let thisIsChar := charTwo (2*a+1) (2*b+1) (2*c+1)
    let := infinite (l:=2*a+1) (m:=2*b+1) (n:=2*c+1) (by omega)
    refine ⟨_,inferInstance,thisIsChar,this,dataC _ D hw (T.three hc h D) ?_ (S a b c hc D)⟩
    intro v
    apply R.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega

#print axioms projective
end
end Harborth.BasePaper.Pencil
