import Mathlib.Tactic
namespace Harborth.EvenScalar

def caps (F y G H : ℤ) : Prop :=
  F ≤ 2 ∧ y ≤ 2 ∧ G ≤ 2 ∧ H ≤ 2 ∧ F+G ≤ 0 ∧ y+H ≤ 0 ∧ F+H ≤ -1 ∧ y+G ≤ -1

def trans (F y G H : ℤ) : Prop :=
  let Y := y + max F 0
  let U := F + max Y 0
  U ≤ 2 ∧ U+G ≤ 0 ∧ U+H ≤ -1 ∧ Y ≤ 2 ∧ Y+H ≤ 0 ∧ Y+G ≤ -1

def translated (F y G H : ℤ) := caps F y G H ∧ trans F y G H ∧ trans G H F y

def strip (F y G H : ℤ) : Prop :=
  (F = 2 ∧ y ≤ -2 ∧ G ≤ -2 ∧ H ≤ -3) ∨
  (F = 1 ∧ y ≤ -1 ∧ G ≤ -1 ∧ H ≤ -2) ∨
  (F = 1 ∧ y = 0 ∧ G ≤ -2 ∧ H ≤ -3) ∨
  (F ≤ -1 ∧ y = 2 ∧ G ≤ -3 ∧ H ≤ -2) ∨
  (F = 0 ∧ y = 2 ∧ G ≤ -3 ∧ H ≤ -3) ∨
  (F ≤ -1 ∧ y = 1 ∧ G ≤ -2 ∧ H ≤ -1) ∨
  (F = 0 ∧ y = 1 ∧ G ≤ -2 ∧ H ≤ -2)

theorem support_table (F y G H : ℤ) (hi : 0 < F ∨ 0 < y) :
    translated F y G H ↔ strip F y G H := by
  unfold translated caps trans strip
  dsimp
  constructor
  · intro h
    rcases hi with hF|hy
    · by_cases h2 : F = 2
      · left; omega
      by_cases hy : y = 0
      · right; right; left; omega
      right; left; omega
    · by_cases h2 : y = 2
      · by_cases h0 : F = 0
        · right; right; right; right; left; omega
        right; right; right; left; omega
      by_cases h0 : F = 0
      · right; right; right; right; right; right; omega
      right; right; right; right; right; left; omega
  · rintro (h|h|h|h|h|h|h) <;> omega

theorem low (F y G H : ℤ) (a : F ≤ 0) (b : y ≤ 0) (c : G ≤ 0) (d : H ≤ 0) :
    translated F y G H ↔ caps F y G H := by
  unfold translated trans caps
  dsimp
  omega

def Allowed (a d f e g h : ℕ) : Prop :=
  translated ((f:ℤ)-d+1) ((e:ℤ)-a+1) ((g:ℤ)-d+1) ((h:ℤ)-a+1)

theorem U_caps {a d e g h : ℕ} (w : Allowed a d (d+1) e g h) :
    e+3 ≤ a ∧ g+3 ≤ d ∧ h+4 ≤ a := by
  unfold Allowed translated trans caps at w
  dsimp at w
  omega

theorem D_caps {a d e g h : ℕ} (w : Allowed a d d e g h) :
    e+1 ≤ a ∧ g+2 ≤ d ∧ h+3 ≤ a ∧ (e+1 = a → g+3 ≤ d ∧ h+4 ≤ a) := by
  unfold Allowed translated trans caps at w
  dsimp at w
  omega

abbrev Coeff (K : Type) := ℕ → ℕ → ℕ → ℕ → K
def Supported {K : Type} [Zero K] (a d : ℕ) (J : Coeff K) :=
  ∀ f e g h, J f e g h ≠ 0 → Allowed a d f e g h

abbrev Short (a d : ℕ) := Fin (d-2) × Fin (a-3)
abbrev Long (a d : ℕ) := Fin (d-1) × Fin (a-2)
abbrev Target (a d : ℕ) := Short a d ⊕ Long a d ⊕ Short a d

def b (a d : ℕ) := (a-2)*(d-1) + 2*(a-3)*(d-2)

theorem size (a d : ℕ) : Fintype.card (Target a d) = b a d := by
  simp only [Target, Short, Long, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,b]
  ring

theorem eight_fourteen : min (b 4 7) (b 7 4) = 22 := by decide

variable {K : Type} [Field K] {a d : ℕ}

def coord (a d : ℕ) : Target a d → ℕ × ℕ × ℕ × ℕ
  | .inl (g,h) => (d+1,a-3,g,h)
  | .inr (.inl (g,h)) => (d,a-2,g,h)
  | .inr (.inr (g,h)) => (d,a-1,g,h)

def extract (a d : ℕ) : Coeff K →ₗ[K] (Target a d → K) where
  toFun J i := let z := coord a d i; J z.1 z.2.1 z.2.2.1 z.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extract_zero {J : Coeff K} (ha : 3 ≤ a) (s : Supported a d J) :
    extract a d J = 0 ↔
    (∀ e g h, a ≤ e+3 → J (d+1) e g h = 0) ∧
    (∀ e g h, a ≤ e+2 → J d e g h = 0) := by
  constructor
  · intro z
    constructor
    · intro e g h he
      by_contra n
      obtain ⟨p,q,r⟩ := U_caps (s _ _ _ _ n)
      obtain rfl : e = a-3 := by omega
      exact n (congrFun z (.inl (⟨g,by omega⟩,⟨h,by omega⟩)))
    · intro e g h he
      by_contra n
      obtain ⟨p,q,r,t⟩ := D_caps (s _ _ _ _ n)
      by_cases m : e+1 = a
      · obtain ⟨u,v⟩ := t m
        obtain rfl : e = a-1 := by omega
        exact n (congrFun z (.inr (.inr (⟨g,by omega⟩,⟨h,by omega⟩))))
      obtain rfl : e = a-2 := by omega
      exact n (congrFun z (.inr (.inl (⟨g,by omega⟩,⟨h,by omega⟩))))
  · rintro ⟨u,v⟩
    funext i
    rcases i with ⟨g,h⟩ | (⟨g,h⟩ | ⟨g,h⟩)
    · exact u (a-3) g h (by omega)
    · exact v (a-2) g h (by omega)
    · exact v (a-1) g h (by omega)

#print axioms support_table
#print axioms extract_zero
#print axioms eight_fourteen
end Harborth.EvenScalar
