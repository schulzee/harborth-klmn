import Even47KeysResponse
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d p q e l m : ℕ} {D : B1 a d} {B : Sequence a d}
set_option maxHeartbeats 1200000

def Yslot (a d : ℕ) : Slot a d := fun _ _ _ r => s r
def zSlot (a d : ℕ) : Slot a d := fun i _ j _ => u i + u j
def remainder (J : Slot a d) : Slot a d := fun _ p q r => J q p q r

def HH (D : B1 a d) (J : Slot a d) :=
  Limits.horizontal D fun p q r => ∑ i, weight u i * J i p q r

def Positive (D : B1 a d) (U : Slot a d) (B : Sequence a d) (j : ℕ) :=
  ∀ p q e l, p ≤ d → q < d → e < a → l ≤ a →
    Compare.Z D s u B (e+l) j p q =
      HH D (U * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩))

theorem diff_HH {δ : K a d →+ K a d} (act : Acts δ p q l e) (D : B1 a d)
    (U : Slot a d) : δ (HH D (yz a d * U * U)) =
      (HH D (U * (mono ⟨p,e,q,l⟩ + mono ⟨q,e,p,l⟩)))^2 := by
  simp only [HH,Limits.horizontal,mul_sum,map_sum,CharTwo.sum_sq,yz,mono,Pi.mul_apply,Pi.add_apply]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  refine Eq.trans (congrArg δ ?_) ((diff_mask act t r i j (U i r j t) _
    (binary_square (D.R (.inr (.inl r)) (.inl (t,j))))).trans (congrArg (· ^ 2) ?_))
  · ring
  · ring

def colCap (d : ℕ) (f : Powers) := f.u+f.v+3 ≤ 2*d

theorem short_free (U : Slot a d) (h : U ∈ spanOf (colCap d))
    (p r : A a) (q : A d) : ∑ i, weight (u (a:=a)) i * U i p q r = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,hf,rfl⟩ := h
    rw [← mul_zero (s (d:=d) p ^ f.s * u q ^ f.v * s r ^ f.y),
      ← free (u_injective (a:=a) (d:=d)) (m:=f.u) (by unfold colCap at hf; omega),mul_sum]
    apply sum_congr rfl; intro i _
    unfold mono; ring
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add]
  | smul c x _ hx =>
    rw [← mul_zero c,← hx,mul_sum]
    apply sum_congr rfl; intro i _
    simp [mul_left_comm]

theorem square_HH (D : B1 a d) {U V : Slot a d} (h : U ∈ spanOf (colCap d))
    (div : V = zSlot a d * U + remainder V) :
    HH D (Yslot a d * U * V) = HH D (yz a d * U * U) := by
  unfold HH
  apply congrArg (Limits.horizontal D)
  funext p q r
  conv_lhs => rw [div]
  simp only [Pi.mul_apply,Pi.add_apply,mul_add,sum_add_distrib]
  have h0 : ∑ i, weight (u (a:=a)) i *
      (Yslot a d i p q r * U i p q r * remainder V i p q r) = 0 := by
    rw [← mul_zero (s (d:=d) r * V q p q r),← short_free U h p r q,mul_sum]
    apply sum_congr rfl; intro i _
    unfold Yslot remainder; ring
  rw [h0,add_zero]
  apply sum_congr rfl; intro i _
  unfold Yslot zSlot yz; ring

theorem positive_response {U V : Slot a d} (h : U ∈ spanOf (colCap d))
    (div : V = zSlot a d * U + remainder V)
    (sq : Compare.square D s u B m = HH D (Yslot a d * U * V)) :
    Positive D U B m := by
  rw [square_HH D h div] at sq
  intro p q e l hp hq he hl
  obtain ⟨δ,hδ⟩ := differentiate hp hq hl he
  apply square_inj
  rw [add_comm e,← diff_square hδ,← diff_HH hδ,sq]

#print axioms positive_response
end
end Harborth.Even47.Ordered
