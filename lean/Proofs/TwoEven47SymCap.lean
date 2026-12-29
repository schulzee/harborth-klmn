import TwoEven47InjectSystem

/-! R95 §10.4. Positive tails start at the rim. Their shifts avoid the central target. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U V : Tail a b} {D : Poly a b}

private theorem rim_high (eu : ∀ i, 0 < i → U.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b))
    (i : ℕ) (hi : 0 < i) :
    U.r i ∈ span a b (fun _ _ s t => a ≤ s+1 ∨ b ≤ t+1) := by
  induction i using backwards U with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [U.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    exact Submodule.add_mem _ (span_mono (by intros; omega) (eu _ hi))
      (shift_mem (ih (by omega)) (by intros; omega))

private theorem sum_at_zero (hu : Regular G U) (hv : Regular G V)
    (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) (hs : rev D = D) :
    U.r 0 + V.r 0 ∈ central a b := by
  let L := span a b fun _ _ s t => s<a ∧ t<b
  have hl : central a b ≤ L := span_mono (by intros; omega)
  have hr : rev (D + (U.r 0 + rev (V.r 0))) ∈ L :=
    span_rev hc (by intros; omega)
  have add (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
  rw [add,add,hs,rev_rev] at hr
  have lu : rev (U.r 0) ∈ L := span_rev (r_mem hu 0) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  have lv : rev (V.r 0) ∈ L := span_rev (r_mem hv 0) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  have low : U.r 0 + V.r 0 ∈ L := by
    have h := L.add_mem (L.add_mem (hl hc) hr) (L.add_mem lu lv)
    convert h using 1
    calc
      _ = (U.r 0 + V.r 0) + (D+D) + (rev (U.r 0)+rev (U.r 0)) + (rev (V.r 0)+rev (V.r 0)) := by
        simp [CharTwo.add_self_eq_zero]
      _ = _ := by ac_rfl
  have source : U.r 0 + V.r 0 ∈ span a b (fun x y _ _ => x<a ∧ y<b) :=
    Submodule.add_mem _ (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (r_mem hu 0))
      (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (r_mem hv 0))
  exact span_mono (by intros;omega) (span_both source low)

theorem sym_cap (hu : Regular G U) (hv : Regular G V)
    (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) (hs : rev D = D)
    (eu : ∀ i, 0 < i → U.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b))
    (ev : ∀ i, 0 < i → V.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b)) :
    (∀ i, 0 < i → U.r i = V.r i) ∧ center U D ∈ central a b ∧ center V D ∈ central a b := by
  have h := sum_at_zero hu hv hc hs
  refine ⟨?_,?_,?_⟩
  · intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have prev : U.r i + V.r i ∈ central a b := by
        by_cases e : i = 0
        · subst i; exact h
        rw [ih (by omega),CharTwo.add_self_eq_zero]
        exact Submodule.zero_mem _
      rw [U.recurs i,V.recurs i,add_add_add_comm,← mul_add] at prev
      have cur : U.e i + V.e i ∈ central a b :=
        Submodule.add_mem _ (span_mono (by unfold dim; intros;omega) (hu.size i))
          (span_mono (by unfold dim; intros;omega) (hv.size i))
      have lo := (central a b).add_mem cur prev
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at lo
      have high : v * (U.r (i+1) + V.r (i+1)) ∈ span a b (fun _ _ s t => a ≤ s ∨ b ≤ t) := by
        rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
        exact shift_mem (Submodule.add_mem _ (rim_high eu _ hi) (rim_high ev _ hi)) (by intros;omega)
      have eq : v * (U.r (i+1) + V.r (i+1)) = 0 := by
        by_contra hn
        obtain ⟨m,hm⟩ := support_nonempty.mpr hn
        have := span_iff.mp lo m hm
        have := span_iff.mp high m hm
        omega
      exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by simp [v]))
  · have hr : rev (U.r 0 + V.r 0) ∈ central a b := span_rev h (by intros;omega)
    rw [show ∀ f g : Poly a b, rev (f+g) = rev f + rev g from fun _ _ => map_add (rename flip) _ _] at hr
    have hh := (central a b).add_mem hc hr
    rw [add_assoc D,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at hh
    exact hh
  · have hh := (central a b).add_mem hc h
    rw [add_assoc D,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm (rev (V.r 0))] at hh
    exact hh

#print axioms sym_cap
end
end Harborth.TwoEven47.Inject
