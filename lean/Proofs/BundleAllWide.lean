import BundleAllTransfer

/-! #129 §5.1. Relax the first-row cap of the two small strips.
Only c ≥ 3 needs derivative extension in PoleCoefficientsAll. -/
namespace Harborth.EvenStage.BundleAll.Wide
open Harborth.PoleCoefficients Harborth.Paper1 Finset Harborth.EvenScalar.Grid.Odd
open Harborth.EvenScalar (Grid Mask Tri)
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

def cut (c : ℕ) := if c ≤ 2 then 0 else c

def Dec (a d L : ℕ) (W : Func K) (P : ℕ → Harborth.EvenScalar.Tri K) :=
  (∀ c ≤ L, P c ∈ StripBox K a d (cut c)) ∧
    W - ∑ c ∈ range (L+1), prepend (d-1+c) (P c) ∈ Box a (d-2)

def splitSpace (a d L : ℕ) : Submodule K (Func K) where
  carrier := {W | ∃ P, Dec a d L W P}
  zero_mem' := by
    refine ⟨0,fun _ _ => Submodule.zero_mem _,?_⟩
    have e (i : ℕ) : prepend i (0 : Harborth.EvenScalar.Tri K) = 0 := by
      funext u s v y; simp [prepend]
    simp [e]
  add_mem' := by
    rintro W U ⟨P,hp,zp⟩ ⟨Q,hq,zq⟩
    refine ⟨P+Q,fun i hi => Submodule.add_mem _ (hp i hi) (hq i hi),?_⟩
    have e (i : ℕ) : prepend (d-1+i) ((P+Q) i) =
        prepend (d-1+i) (P i) + prepend (d-1+i) (Q i) := by
      funext u s v y; simp [prepend,mul_add]
    simp only [e,sum_add_distrib,add_sub_add_comm]
    exact Submodule.add_mem _ zp zq
  smul_mem' := by
    rintro c W ⟨P,hp,zp⟩
    refine ⟨c • P,fun i hi => Submodule.smul_mem _ c (hp i hi),?_⟩
    have e (i : ℕ) : prepend (d-1+i) ((c • P) i) =
        c • prepend (d-1+i) (P i) := by
      funext u s v y; simp [prepend]; ring
    simp only [e,← Finset.smul_sum,← smul_sub]
    exact Submodule.smul_mem _ c zp

lemma split_mono {f e g h : ℕ} (hd : 2 ≤ d) (w : Allowed a d L 0 f e g h ∧ (d+2 ≤ f → f+e+1 ≤ a+d)) :
    mono f e g h ∈ splitSpace (K:=K) a d L := by
  unfold Allowed Fits at w
  by_cases small : f ≤ d-2
  · refine ⟨0,fun _ _ => Submodule.zero_mem _,?_⟩
    have eq (i : ℕ) : prepend i (0 : Harborth.EvenScalar.Tri K) = 0 := by
      funext u s v y; simp [prepend]
    simp only [Pi.zero_apply,eq,sum_const_zero,sub_zero]
    exact Submodule.subset_span ⟨_,_,_,_,small,by omega,rfl⟩
  let c := f+1-d
  have cl : c ≤ L := by unfold c; omega
  let U : Harborth.EvenScalar.Tri K := fun s v y => s^e*v^g*y^h
  let P := fun j => if j=c then U else 0
  refine ⟨P,?_,?_⟩
  · intro j _
    unfold P
    split
    next h =>
      apply Submodule.subset_span
      refine ⟨e,g,_,?_,?_,?_,rfl⟩ <;> unfold cut <;> unfold c at * <;> split <;> omega
    exact Submodule.zero_mem _
  rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))]
  · have eq : prepend (d-1+c) (P c) = mono f e g h := by
      funext u s v y
      simp only [prepend,show d-1+c=f by unfold c; omega,P,if_true,U,mono]; ring
    rw [eq,sub_self]; exact Submodule.zero_mem _
  intro j _ hj
  funext u s v y; simp [prepend,P,hj]

variable [CharP K 2]
    (G : Grid K (2*a+1) (2*d)) (D : Data K (2*a+1) (2*d))
    (R : Mask K (2*a+1) (2*d)) (C : Fin (2*d) → EdgeVec K (2*a+1) (2*d))
    {B A : Pairing K (2*a+1) (2*d)} {W : Func K} {P : ℕ → Harborth.EvenScalar.Tri K}

theorem expand (hs : D.x = G.s) (hu : D.u = G.u)
    {B A : Pairing K (2*a+1) (2*d)} (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    {W : Func K} {P : ℕ → Harborth.EvenScalar.Tri K} (dec : Dec a d L W P)
    (hd : 2 ≤ d) {p k : ℕ} (hpd : p ≤ d) (hk : k+2 ≤ a) (q l : ℕ) :
    raw D p q k l W = ∑ c ∈ range (L+1),
      power G.u (p+(d-1+c)) * bracket G R (P c) k q l := by
  have h := raw_small D hp hA (p:=p) (q:=q) (k:=k) (l:=l) dec.2 (by omega) (by omega)
  rw [map_sub,map_sum,sub_eq_zero] at h
  rw [h]
  exact sum_congr rfl fun c hc => strip_raw G D R C hs hu hl
    (dec.1 c (Nat.le_of_lt_succ (mem_range.mp hc))) hk _ _ _ _
theorem descent (hs : D.x = G.s) (hu : D.u = G.u)
    (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    (ind : Independent G) (bin : Binary R) (dec : Dec a d L W P)
    (hd : 2 ≤ d) (hL : L < d) (keys : Tiers D L W) :
    ∀ c ≤ L, Vanish G R c (P c) := by
  intro c hc
  suffices step : ∀ c ≤ L, (∀ t, c < t → t ≤ L → Vanish G R t (P t)) → Vanish G R c (P c) by
    generalize he : L-c = n
    induction n using Nat.strong_induction_on generalizing c with
    | h n ih =>
      exact step c hc (fun t ht htl => ih (L-t) (by omega) t htl rfl)
  clear hc c
  intro c hc ih
  have reduce (p k q l : ℕ) (hpc : p+c ≤ d) (hk : k+2 ≤ a)
      (hq : q ≤ d+c) (hy : l ≤ a+c) :
      raw D p q k l W = (if p+c = d then 1 else 0) * bracket G R (P c) k q l := by
    rw [expand G D R C hs hu hp hA hl dec hd (p:=p) (by omega) hk q l,sum_eq_single_of_mem c (mem_range.mpr (by omega))]
    · unfold power
      rw [power_sum G.hu _ (by omega)]
      split_ifs <;> first | rfl | omega
    intro t ht htc
    have ht' := mem_range.mp ht
    rcases lt_or_gt_of_ne htc with h|h
    · unfold power
      rw [power_sum G.hu _ (by omega),if_neg (by omega),zero_mul]
    rw [ih t h (by omega) k q l hk (by omega) (by omega),mul_zero]
  have first (k q l : ℕ) (hk : k+2 ≤ a) (hkc : k+c ≤ a) (hq : q < d+c) (hy : l ≤ a+c) :
      bracket G R (P c) k q l = 0 := by
    have eq := shift D W (d-c-1) q k l
    rw [keys c hc _ _ _ _ (by omega) hq hkc hy,
      reduce _ _ _ _ (by omega) hk (by omega) hy,if_pos (by omega),one_mul,
      reduce _ _ _ _ (by omega) hk (by omega) hy,if_neg (by omega),zero_mul,sub_zero] at eq
    exact eq
  intro k q l hk hq hy
  by_cases small : c ≤ 2
  · exact first k q l hk (by omega) hq hy
  have box := dec.1 c hc
  rw [cut,if_neg small] at box
  exact extend G R ind bin (by omega) box
    (fun k q l hkc => first k q l (by omega) hkc) hk hq hy

theorem recover (hs : D.x = G.s) (hu : D.u = G.u)
    (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    (ind : Independent G) (bin : Binary R) (dec : Dec a d L W P)
    (hd : 2 ≤ d) (hL : L < d) (keys : Tiers D L W)
    (Q : ℕ → Func K) {j : ℕ} (start : Q 0 = W)
    (div : ∀ i < j, Q i = fun u s v y => (u-v)*Q (i+1) u s v y)
    (box : ∀ i < j, Q (i+1) ∈ Box a (2*d-2)) :
    Tests D (Q j) a := by
  apply transport D hp hA (by omega) Q _ div box
  rw [start]
  intro p q k l hpd hq hk hy
  rw [expand G D R C hs hu hp hA hl dec hd hpd hk]
  apply sum_eq_zero
  intro c hc
  by_cases h : p+c < d
  · unfold power
    rw [power_sum G.hu _ (by omega),if_neg (by omega),zero_mul]
  rw [descent G D R C hs hu hp hA hl ind bin dec hd hL keys c
    (Nat.le_of_lt_succ (mem_range.mp hc)) k q l hk (by omega) (by omega),mul_zero]

#print axioms recover
end
end Harborth.EvenStage.BundleAll.Wide
