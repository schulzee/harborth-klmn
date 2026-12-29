import DetectorGeneric

/-! Rectangular polynomial spaces for the balanced detector argument.
The bounds count coefficients, so a zero bound represents the zero space. -/
namespace Harborth.Paper2.Balanced
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {r s a b n : ℕ} {f g : K → K → K}

def Box (r s : ℕ) (f : K → K → K) :=
  ∃ c : Fin r × Fin s → K, ∀ x y, f x y = ∑ p, c p * x ^ p.1.val * y ^ p.2.val

lemma Box.of_zero (h : r = 0 ∨ s = 0) (hf : Box r s f) : f = 0 := by
  obtain ⟨c,e⟩ := hf
  funext x y
  rcases h with rfl|rfl <;> simp [e]

lemma Box.monoTerm (k : K) (i : Fin r) (j : Fin s) :
    Box r s (fun x y => k * x ^ i.val * y ^ j.val) := by
  refine ⟨fun p => if p = (i,j) then k else 0, ?_⟩
  intro x y; simp [ite_mul]

lemma Box.sum {ι : Type} [Fintype ι] (t : ι → K → K → K) (h : ∀ i, Box r s (t i)) :
    Box r s (fun x y => ∑ i, t i x y) := by
  choose c hc using h
  refine ⟨fun p => ∑ i, c i p, ?_⟩
  intro x y
  simp only [hc, Finset.sum_mul]
  exact Finset.sum_comm

lemma Box.add (hf : Box r s f) (hg : Box r s g) :
    Box r s (fun x y => f x y + g x y) := by
  obtain ⟨c,e⟩ := hf
  obtain ⟨d,j⟩ := hg
  exact ⟨fun p => c p + d p,fun x y => by simp [e,j,add_mul,Finset.sum_add_distrib]⟩

lemma Box.enlarge (hf : Box r s f) (hr : r ≤ a) (hs : s ≤ b) : Box a b f := by
  obtain ⟨c,e⟩ := hf
  rw [show f = _ from funext fun x => funext fun y => e x y]
  exact Box.sum (fun p x y => c p * x ^ p.1.val * y ^ p.2.val)
    fun p => Box.monoTerm (c p) (p.1.castLE hr) (p.2.castLE hs)

lemma Box.shift (hf : Box r s f) : Box (r+1) s (fun x y => x * f x y) := by
  obtain ⟨c,e⟩ := hf
  have h := Box.sum (fun p : Fin r × Fin s => fun x y => c p * x ^ p.1.succ.val * y ^ p.2.val)
    fun p => Box.monoTerm (c p) p.1.succ p.2
  convert h using 1
  funext x y
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.val_succ,pow_succ]; ring

lemma Box.flip (hf : Box r s f) : Box s r (fun x y => f y x) := by
  obtain ⟨c,e⟩ := hf
  refine ⟨fun p => c p.swap, ?_⟩
  intro x y
  dsimp only; rw [e]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp; ring

lemma Box.factor [CharP K 2] {w : Fin n → K} (hw : Function.Injective w)
    (hf : Box (r+1) (s+1) f) (h : r+s < n) (d : ∀ i, f (w i) (w i) = 0) :
    ∃ g, Box r s g ∧ ∀ x y, f x y = (x+y) * g x y := by
  obtain ⟨c,e⟩ := hf
  have eq (x y) : f x y = evalBivar c x y := e x y
  have diag (i) : evalBivar c (w i) (w i) = 0 := (eq _ _).symm.trans (d i)
  by_cases hs : s = 0
  · have z := (bivar_factor_diag h hw c diag).1 hs
    refine ⟨0,⟨0,by simp⟩,?_⟩
    simp [eq,z,evalBivar]
  by_cases hr : r = 0
  · have dd (i) : evalBivar (fun p : Fin (s+1) × Fin (r+1) => c p.swap) (w i) (w i) = 0 := by
      rw [← diag i]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp; ring
    have z := (bivar_factor_diag (by omega : s+r<n) hw _ dd).1 hr
    have cz : c = 0 := funext fun p => congrFun z p.swap
    refine ⟨0,⟨0,by simp⟩,?_⟩
    simp [eq,cz,evalBivar]
  obtain ⟨t,ht,_⟩ := (bivar_factor_diag h hw c diag).2 (by omega) (by omega)
  refine ⟨fun x y => ∑ p, t p * x ^ p.1.val * y ^ p.2.val, ⟨t,fun _ _ => rfl⟩, ?_⟩
  intro x y; rw [eq,ht,char2_sub_eq_add]

lemma symmetric_quotient [CharP K 2] (h : ∀ x y, f x y = (x+y)*g x y)
    (s : ∀ x y, f x y = f y x) : ∀ x y, g x y = g y x := by
  intro x y
  by_cases e : x = y
  · rw [e]
  have ne : x+y ≠ 0 := by rw [← char2_sub_eq_add]; exact sub_ne_zero.mpr e
  apply mul_left_cancel₀ ne
  rw [← h,s,add_comm x y, ← h]

#print axioms Box.factor
end
end Harborth.Paper2.Balanced
