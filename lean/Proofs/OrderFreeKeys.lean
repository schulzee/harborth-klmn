import OrderFreePoly
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] {N M n k : ℕ} {A : Axis N} {P : Axis M}
variable {u : Fin N → K} {s : Fin M → K} (X : Tests A u n) (Y : Tests P s k)
variable (r w : Fin n) (a b : Fin k)

set_option maxHeartbeats 1000000 in
theorem term_ok (hN : N = 2*n) (hm : M = 2*n ∧ k = n ∨ M = 2*n+1 ∧ k = n+1)
    (hn : 2 ≤ n) (x y : Slot) (h : caps n x y) :
    OK A P (r < w ∧ a < b) (weight u s (term u s x y) (X.val r) (Y.val a) (X.val w) (Y.val b)) := by
  rcases x with ⟨f,e⟩
  rcases y with ⟨g,t⟩
  change f+g ≤ 2*n-2 ∧ e+t ≤ 2*n-2 ∧ f+t ≤ 2*n-3 ∧ e+g ≤ 2*n-3 at h
  have eq : weight u s (term u s (f,e) (g,t)) (X.val r) (Y.val a) (X.val w) (Y.val b) =
      tensor (mon X r w (f+1) g) (mon Y a b (e+1) t) +
      tensor (mon X r w (f+1) g) (mon Y a b e (t+1)) +
      tensor (mon X r w f (g+1)) (mon Y a b (e+1) t) +
      tensor (mon X r w f (g+1)) (mon Y a b e (t+1)) := by
    funext i j
    simp only [weight,term,tensor,mon,node,pow_succ,Pi.add_apply]
    ring
  rw [eq]
  apply OK.add
  · apply OK.add
    · apply OK.add
      all_goals apply mon_ok X Y _ _ _ _ _ _ _ _ hN hm rfl hn <;> omega
    · apply mon_ok X Y _ _ _ _ _ _ _ _ hN hm rfl hn <;> omega
  · apply mon_ok X Y _ _ _ _ _ _ _ _ hN hm rfl hn <;> omega

theorem eval_ok (hN : N = 2*n) (hm : M = 2*n ∧ k = n ∨ M = 2*n+1 ∧ k = n+1)
    (hn : 2 ≤ n) (c : Coeff K n) :
    OK A P (r < w ∧ a < b) (weight u s (eval u s c) (X.val r) (Y.val a) (X.val w) (Y.val b)) := by
  let W := fun J => weight u s J (X.val r) (Y.val a) (X.val w) (Y.val b)
  have h : W (eval u s c) = ∑ t : ↥(support n), c t • (W (term u s t.val.1 t.val.2) +
      W (term u s t.val.2 t.val.1)) := by
    funext i j
    simp only [W,weight,eval,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    ring
  change OK _ _ _ (W _)
  rw [h]
  apply OK.sum
  intro t
  have ht : caps n t.val.1 t.val.2 := support_caps t.property
  have ht' : caps n t.val.2 t.val.1 := by unfold caps at *; omega
  exact ((term_ok X Y r w a b hN hm hn _ _ ht).add
    (term_ok X Y r w a b hN hm hn _ _ ht')).smul _

#print axioms eval_ok
end
end Harborth.OrderFree
