import Even47KeysMom
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

variable {U : ℕ → Slot a d}

def Past (D : B1 a d) (J : Slot a d) (c : ℕ) :=
  ∀ p e g h, p+c < d → e < a → g+p < 2*d → h+p < a+d → hmon D J p e g h = 0

theorem descend_zero (tw : Tower J U) (prev : Past D J c)
    (hp : p ≤ d) (hc : p+c < d+m) (he : e < a) (hg : g+p < 2*d) (hh : h < a) :
    hmon D (U m) p e g h = 0 := by
  induction p generalizing g m with
  | zero => exact hmon_zero D (tw.cap _) _ _ _
  | succ p ih =>
    cases m with
    | zero =>
      rw [tw.start]
      exact prev _ _ _ _ hc he hg (by omega)
    | succ m =>
      have t := hmon_rec D tw m p e g h (by omega)
      rw [ih (g:=g) (m:=m) (by omega) (by omega) (by omega),
        ih (g:=g+1) (m:=m+1) (by omega) (by omega) (by omega),add_zero] at t
      exact t.symm

theorem descend_eq (tw : Tower J U) (prev : Past D J c)
    (hp : p ≤ d) (hc : p+c = d+m) (hcd : c ≤ d) (he : e < a) (hg : g < d) (hh : h < a) :
    hmon D (U m) p e g h = hmon D J (d-c) e g h := by
  induction m generalizing p with
  | zero => rw [tw.start,show p=d-c by omega]
  | succ m ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have t := hmon_rec D tw m p e g h (by omega)
    rw [descend_zero tw prev (p:=p) (m:=m+1) (g:=g+1)
      (by omega) (by omega) he (by omega) hh,add_zero] at t
    rw [← t]; exact ih (by omega) (by omega)

theorem slices_zero (hd : 0 < d) (tw : Tower J U) (alt : AltRows J)
    (prior : Prior D J U (level a d+1)) (hz : ∀ b r t, J b r t r = 0)
    (hm : m ≤ level a d) (r : A a) (b t : A d) : slices U m r b t = 0 := by
  have al := divisions hd tw alt prior
  induction m with
  | zero => simp only [slices,tw.start,hz]
  | succ m ih =>
    by_cases eq : b = t
    · subst b; exact (al _ (by omega : m+1 ≤ level a d+1)).2 r t
    have z := ih (by omega)
    rw [tower_quotient tw (al m (by omega))] at z
    have n : u (a:=a) b + u t ≠ 0 := by rw [Ne,CharTwo.add_eq_zero,u_injective.eq_iff]; exact eq
    exact (mul_eq_zero.mp z).resolve_left n

def HorizontalTests (D : B1 a d) (J : Slot a d) := Past D J 0

theorem horizontal_stage (ha : 0 < a) (hd : 0 < d) (sh : Shape (i+1) Q)
    (eq : J = wSlot a d * Q) (tw : Tower J U) (alt : AltRows J)
    (prior : Prior D J U (level a d+1)) (hz : ∀ b r t, J b r t r = 0) :
    HorizontalTests D J := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro e g h hp he hg hh
    by_cases low : p+min a d ≤ d
    · rw [eq]; exact hmon_low D sh low e g h
    let c := d-p
    have hl : 0 < c := by unfold c; omega
    have hc : c ≤ level a d := by unfold level c; omega
    have cp : p+c=d := by unfold c; omega
    have prev : Past D J c :=
      fun x v y t hx hv hy ht => ih x (by omega) v y t (by omega) hv hy ht
    have base : ∀ e g h, e < a → g < d → h < a → ht D (cm Q p) e g h = 0 := by
      intro E G H hE hG hH
      have z := prior.2 c hl (by omega) d G E H le_rfl hG hE hH.le
      have zs : Compare.Z D s u (slices U) (E+H) c d G = 0 := by
        simp only [Compare.Z,Compare.row,slices_zero hd tw alt prior hz hc,mul_zero,sum_const_zero]
      rw [zs,hh_split] at z
      change 0 = hmon D (U c) d E G H + hmon D (U c) G E d H at z
      rw [descend_eq tw prev (m:=c) (g:=G) le_rfl rfl (by omega) hE hG hH,
        descend_zero tw prev (p:=G) (m:=c) (g:=d) (by omega) (by omega) hE (by omega) hH,add_zero,
        show d-c=p by omega,eq,hmon_cm] at z
      exact z.symm
    rw [eq,hmon_cm]
    exact grow ha hd sh hl cp base c le_rfl e g h he (by omega) (by omega)

#print axioms horizontal_stage
end
end Harborth.Even47.Ordered
