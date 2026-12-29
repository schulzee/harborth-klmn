import ThreeOdd47TransferInduct
import ThreeOdd47FirstExchange

/-! R96 §9.2. Product identities and scalar extraction. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index Finset
variable {G : B1 a b 1} {S : System a b}

def L (u w : ℕ) : Poly a b := mono (2*u) (2*w) 0 0
def W (S : System a b) (n : ℕ) := X 1 * S.A.r n + X 3 * S.B.r n
def d (S : System a b) (n : ℕ) := X 1 * S.A.e n + X 3 * S.B.e n
def F (G : B1 a b 1) (S : System a b) (n : ℕ) (f : Poly a b) := M G (xi * S.r n * f)
def sq (G : B1 a b 1) (S : System a b) (i u w : ℕ) :=
  M G (xi * L u w * (X 1 * (S.A.r i)^2 + X 3 * (S.B.r i)^2))

def MaskGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  F G S 0 (L u w * W S (2*i)) =
    F G S (2*i) (L u w * rev (W S 0)) + F G S 0 (rev (L u w) * rev (W S (2*i)))

def DirectGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  F G S 0 (L u w * W S (2*i)) =
    sq G S i u w + ∑ l ∈ range (2*i), F G S (l+1) (L u w * d S (2*i-(l+1)))

def peak (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :=
  F G S 0 (onMono (a:=a) (b:=b) (fun x y s t =>
    if u+1=i ∧ x+2*i=a ∧ s+1=a then
      mono (a-2) (y+t+2*w+1-b) (a-1) (min (y+t+2*w+1) b)
    else 0) f)

def SumGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  (∀ q, high a b i u w q → phi G S q = 0) →
  ∑ l ∈ range (2*i), F G S (l+1) (L u w * d S (2*i-(l+1))) =
    peak G S i u w (S.r (2*i))

def ReflectedGoal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
  Prepared G S → First.DoneX G S → ∀ i u w : ℕ, 2 ≤ i → u < i → 0 < w → w < i →
  (∀ q, high a b i u w q → phi G S q = 0) →
  F G S (2*i) (L u w * rev (W S 0)) + F G S 0 (rev (L u w) * rev (W S (2*i))) =
    peak G S i u w (S.r (2*i))

end
end Harborth.ThreeOdd47.Slot.Transfer
