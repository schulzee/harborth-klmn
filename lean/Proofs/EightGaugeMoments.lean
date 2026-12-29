import EightGaugeAt
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.EvenScalar Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1200000
variable {D : Data K (2*m+1) 8} {r : Fin (2*m+1)} {T : Finset (Fin 8)} {P : Poly K m}

private lemma sparse_columns (u : Fin 8 → K) (hu : Function.Injective u) (thin : T.card ≤ 5)
    (v : Fin 8 → K) (supp : ∀ b ∉ T, v b = 0)
    (z : ∀ l ≤ 5, (∑ b, v b * u b ^ l) = 0) : v = 0 := by
  let e := (Fintype.equivFin T).symm
  let f : Fin (Fintype.card T) → Fin 8 := fun i => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have eq : v ∘ f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp inj)
    intro i
    rw [← z i.val (by have h := Fintype.card_coe T; omega)]
    apply Fintype.sum_of_injective f inj
    · intro b out
      have hb : b ∉ T := fun t => out ⟨e.symm ⟨b,t⟩,by simp [f]⟩
      rw [supp b hb,zero_mul]
    exact fun _ => rfl
  funext b
  by_cases t : b ∈ T
  · simpa [f] using congrFun eq (e.symm ⟨b,t⟩)
  exact supp b t

theorem gauge_moments [CharP K 2] (hm : 3 ≤ m) (g : GaugeAt D r T P)
    (ht : T.card ≤ 5) (em : emom D (fun a i j => D.bit r i a j) P) :
    ∃ N : Fin 8 → ℕ → K, (∀ j ∉ T, ∀ l, N j l = 0) ∧
      ∀ p q l : ℕ, p ≤ 1 → q ≤ 6 → l ≤ m+2 →
      VV D r (fun u v y => (u^2 * value P u y) * u^p * v^q * y^l) =
      ∑ j, lagrangeWeight D.u j * D.u j^(p+q) * N j l := by
  obtain ⟨d,c,b,e⟩ := g
  let M := fun i j a => D.matrix r i a j - (d i j + c i a + b a j)
  let N := fun (j : Fin 8) (p l : ℕ) => ∑ i, ∑ a,
    lagrangeWeight D.u i * lagrangeWeight D.x a * D.u i^p * D.x a^l *
      (D.u i^2 * value P (D.u i) (D.x a)) * M i j a
  have off (j) (hj : j ∉ T) (p l) : N j p l = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun a _ => ?_
    by_cases h : value P (D.u i) (D.x a) = 0
    · simp [h]
    simp [M,e i j a hj h]
  let F := fun (p q l : ℕ) (u v y : K) => (u^2 * value P u y) * u^p * v^q * y^l
  have rep (p q l : ℕ) (hp : p ≤ 1) (hq : q ≤ 6) (hl : l ≤ m+2) :
      VV D r (F p q l) = ∑ j, lagrangeWeight D.u j * D.u j^q * N j p l := by
    have box : Box 6 6 (2*m-1) (F p q l) := by
      simpa only [F,mul_assoc] using (H_box P).mul (Box.powers p q l)
        (g:=6) (h:=6) (i:=2*m-1) (by omega) (by omega) (by omega)
    rw [replace_gauge hm d c b box,pathSum,sum_comm]
    simp only [N,M,F,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

  refine ⟨fun j l => N j 0 l,fun j hj l => off j hj 0 l,?_⟩
  intro p q l hp hq hl
  rw [rep p q l hp hq hl]
  have recN (j) : N j 1 l = D.u j * N j 0 l := by
    let v := fun j => lagrangeWeight D.u j * (N j 1 l + D.u j * N j 0 l)
    have z : v = 0 := by
      apply sparse_columns D.u D.hu ht
      · intro i hi
        simp [v,off i hi]
      intro t ht'
      have h : VV D r (F 1 t l + F 0 (t+1) l) = 0 := by
        have eq : F 1 t l + F 0 (t+1) l =
            (fun u v y => (u+v) * (u^2 * value P u y) * v^t * y^l) := by
          funext u v y
          simp only [F,Pi.add_apply,pow_succ]
          ring
        rw [eq]
        exact em t l ht' hl
      rw [map_add,rep _ _ _ (by decide) (by omega) hl,rep _ _ _ (by decide) (by omega) hl,
        ← sum_add_distrib] at h
      rw [← h]
      exact sum_congr rfl fun i _ => by simp only [v,pow_succ]; ring
    have zz : lagrangeWeight D.u j * (N j 1 l + D.u j * N j 0 l) = 0 := congrFun z j
    apply add_right_cancel (b := D.u j * N j 0 l)
    rw [(mul_eq_zero.mp zz).resolve_left (lagrangeWeight_ne_zero D.hu j),CharTwo.add_self_eq_zero]
  refine sum_congr rfl fun j _ => ?_
  interval_cases p
  · simp
  · rw [recN,pow_add,pow_one]; ring

#print axioms gauge_moments
end
end Harborth.EvenStage.Eight

