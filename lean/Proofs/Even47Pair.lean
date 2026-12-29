import Even47Path
import Even47Moment
namespace Harborth.Even47.Path
open Finset
noncomputable section
variable {a d : ℕ} {k : Type} [Field k] [Algebra F k] [CharP k 2]

abbrev Kernel (k : Type) (a d : ℕ) := A a → A d → Grid k a d
def pair (M : Kernel k a d) (x y : Grid k a d) :=
  applyGrid x fun p i => applyGrid y (M p i)

omit [Algebra F k] [CharP k 2] in
theorem exchange (M : Kernel k a d) (x y : Grid k a d) :
    pair M x y = pair (fun p i r q => M r q p i) y x := by
  let t (e f : A a × A d) := x e.1 e.2 * (y f.1 f.2 * M e.1 e.2 f.1 f.2)
  calc
    _ = ∑ e, ∑ f, t e f := by simp only [pair,applyGrid,t,Fintype.sum_prod_type,mul_sum]
    _ = ∑ f, ∑ e, t e f := sum_comm
    _ = _ := by
      simp only [t,Fintype.sum_prod_type,pair,applyGrid,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [CharP k 2] in
theorem via_zero (D : B1 a d) {x : Grid k a d} (hx : cycle x) (y : Grid k a d) :
    pair (via D) x y = 0 := by
  rw [exchange]
  unfold pair
  have h (p : A a) (i : A d) : applyGrid x (fun r q => via D r q p i) = 0 :=
    separated hx (fun r => algebraMap F k (D.R (.inr (.inl r)) (.inl (p,i))))
      (fun q => algebraMap F k (D.R (.inr (.inr q)) (.inl (p,i))))
  simp_rw [h]
  simp [applyGrid]

theorem split (D : B1 a d) (x y : Grid k a d) (h : cycle x ∨ cycle y) :
    pair (entry D) x y = pair (via D) x y + pair (via D) y x := by
  rcases h with hx|hy
  · rw [via_zero D hx,zero_add,exchange]
    unfold pair
    simp_rw [reverse D _ _ hx, replace D _ _ hx]
  · rw [via_zero D hy,add_zero]
    unfold pair
    simp_rw [replace D _ _ hy]

def mon (s : A a → k) (u : A d → k) (b c : ℕ) : Grid k a d :=
  fun p i => (weight s p * s p ^ b) * (weight u i * u i ^ c)

omit [Algebra F k] in
theorem mon_cycle {s : A a → k} {u : A d → k} (hs : Function.Injective s)
    (hu : Function.Injective u) {b c : ℕ} (hb : b+2 ≤ 2*a) (hc : c+2 ≤ 2*d) :
    cycle (mon s u b c) := by
  have z {n : ℕ} {v : A n → k} (hv : Function.Injective v) {e : ℕ}
      (he : e+2 ≤ 2*n) : ∑ i, weight v i * v i ^ e = 0 := by
    have hcard : Fintype.card (A n) = 2*n := Fintype.card_fin _
    rw [power hv e (by omega),if_neg (by omega)]
  constructor
  · intro r
    simp only [mon,← mul_sum,z hu hc,mul_zero]
  · intro q
    simp only [mon,← sum_mul,z hs hb,zero_mul]

#print axioms split
#print axioms mon_cycle
end
end Harborth.Even47.Path
