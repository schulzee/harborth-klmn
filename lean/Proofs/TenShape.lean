import TenDefs
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 OrderOne.Shift
noncomputable section
variable {K : Type} [Field K]

def Final (J : Arr K) := ∀ i j k l, J i j k l ≠ 0 →
  (4 ≤ k.val → i.val ≤ 4) ∧ (i.val = 6 → k.val ≤ 1) ∧
    (i.val = 5 → k.val ≤ 3 ∧ (k.val = 3 → l.val = 0 ∧ j.val ≤ 2))

def value {n : ℕ} (P : Fin n → Fin 3 → K) (s v : K) :=
  ∑ i, ∑ j, P i j * s^i.val * v^j.val

def Aux (D : Data K 9 10) (r : Row) (t : Col) (P : K → K → K) :=
  ∀ a q b : ℕ, a ≤ 1 → q ≤ 6 → b ≤ 6 →
    HH D r t (fun s v y => (s+y)*P s v*s^a*v^q*y^b) = 0

def NoG (J : Arr K) := ∀ i j k l, i.val = 6 → J i j k l = 0

def CaseI (D : Data K 9 10) (r : Row) (t : Col) (J : Arr K) :=
  ∃ (δ : ℕ) (Q : Fin 2 → Fin 3 → K), (δ = 0 ∨ δ = 2) ∧ Q ≠ 0 ∧
    Aux D r t (fun s v => s^δ * value Q s v) ∧
    (NoG J ∨ (δ = 0 ∧ ∀ s v y, colStrip J 6 s v y = value Q s v))

def cubic (J : Arr K) (g : Fin 3) :=
  J ⟨5,by decide⟩ ⟨g.val,by omega⟩ ⟨3,by decide⟩ ⟨0,by decide⟩

def CaseII (D : Data K 9 10) (r : Row) (t : Col) (J : Arr K) :=
  NoG J ∧ ∃ P : Fin 3 → Fin 3 → K, P 2 = cubic J ∧ Aux D r t (value P)

end
end Harborth.EvenStage.Ten

