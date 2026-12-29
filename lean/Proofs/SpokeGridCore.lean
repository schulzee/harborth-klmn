import ResidueDoubleBasics
import PencilInterpolation

/-! Section 4, Step 1. A grid function of per-slot bidegree (d,1)
is determined by horizontal incidence and the simultaneous trace. -/
namespace Harborth.BasePaper.Spoke.GridCore
open Harborth.ResidueDouble Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {d : ℕ}

lemma two {f : K → K} (hf : Deg 1 f) {a b : K} (ne : a ≠ b)
    (ha : f a = 0) (hb : f b = 0) (x : K) : f x = 0 := by
  let v : Fin 2 → K := ![a,b]
  have inj : Function.Injective v := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [v,ne,ne.symm] at e ⊢
  exact hf.zero inj (by simp) (by intro i; fin_cases i; exact ha; exact hb) x

lemma except [Infinite K] {f : K → K} (hf : Deg d f) (a : K)
    (h : ∀ b, b ≠ a → f b = 0) (x : K) : f x = 0 :=
  hf.extend (g:=fun _ => 0) (m:=0) ⟨0,by simp,by simp⟩ {a} (Set.finite_singleton a)
    (fun b hb => h b hb) x

theorem exclusion [Infinite K] (F : K → K → K → K → K)
    (fx : ∀ y u v, Deg d (fun x => F x y u v))
    (fy : ∀ x u v, Deg 1 (fun y => F x y u v))
    (fu : ∀ x y v, Deg d (fun u => F x y u v))
    (fv : ∀ x y u, Deg 1 (fun v => F x y u v))
    (s : Fin 3 → K) (t : Fin (2*d) → K) (hs : Function.Injective s)
    (ht : Function.Injective t) (hd : 0 < d)
    (trace : ∀ x u, F x x u u = 0)
    (horizontal : ∀ i j k, F (t j) (s i) (t k) (s i) = 0) :
    ∀ x y u v, F x y u v = 0 := by
  have diagonal (x u y : K) : F x y u y = 0 := by
    apply (Deg.diag (F:=fun y v => F x y u v) (fy x u) (fun y => fv x y u)).zero hs (by simp)
    intro i
    apply (fx _ _ _).zero ht (by simp; omega)
    intro j
    exact (fu _ _ _).zero ht (by simp; omega) (horizontal i j) u
  have first (x u v : K) : F x x u v = 0 := by
    refine except (fu x x v) x ?_ u
    intro w ne
    exact two (fv x x w) ne (trace x w) (diagonal x w x) v
  intro x y u v
  refine except (fv x y u) x ?_ v
  intro w ne
  exact two (fy x u w) ne (diagonal x u w) (first x u w) y

lemma independent [Infinite K] {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P]
    (a : I → K) (j : I → ℕ)
    (inj : ∀ i k, P i → P k → j i = j k → i = k)
    (zero : ∀ x : K, ∑ i, (if P i then a i else 0) * x ^ j i = 0) :
    ∀ i, P i → a i = 0 := by
  have e : Pencil.series (fun i => if P i then a i else 0) j = 0 := by
    apply Polynomial.funext
    intro x
    rw [Pencil.series_eval,eval_zero,zero]
  intro i hi
  have z := congrArg (fun p : K[X] => p.coeff (j i)) e
  simp only [Pencil.series_coeff,coeff_zero] at z
  rw [sum_eq_single_of_mem i (mem_univ i)] at z
  · simpa [hi] using z
  · intro k _ ne
    split_ifs with eq hk
    · exact (ne (inj _ _ hk hi eq)).elim
    all_goals rfl
end
end Harborth.BasePaper.Spoke.GridCore
