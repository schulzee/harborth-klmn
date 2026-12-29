import Even47CubeRank
import Even47Table
namespace Harborth.Even47.Cube
open Finset Polynomial
noncomputable section
variable {T I : Type} [DecidableEq T] [Fintype T] [Fintype I]

abbrev Single (T : Type) := MvPolynomial (T ⊕ T) F
abbrev Double (T : Type) := MvPolynomial (T ⊕ T × Bool) F
def put (x : T → Bool) : Single T →+* Double T :=
  (MvPolynomial.rename (Sum.map id (fun t => (t,x t)))).toRingHom
def mix (x y : T → Bool) : Double T →+* Double T :=
  (MvPolynomial.rename (Sum.map id (fun t => (t.1,if t.2 then y t.1 else x t.1)))).toRingHom
def bit (s : Finset T) (t : T) := decide (t ∈ s)
def label (t : T) (b : Bool) : Double T := MvPolynomial.X (.inr (t,b))

omit [Fintype T] [DecidableEq T] in
theorem put_mix (x y : T → Bool) (b : Bool) :
    (mix x y).comp (put (fun _ => b)) = put (if b then y else x) := by
  apply RingHom.ext
  intro p
  simp only [mix,put,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]
  congr 2
  funext i
  cases i <;> cases b <;> rfl

omit [Fintype T] [DecidableEq T] in
theorem mix_inj (x : T → Bool) : Function.Injective (mix x (fun t => !x t)) := by
  apply MvPolynomial.rename_injective
  rintro (i|⟨t,b⟩) (j|⟨u,c⟩) <;> simp
  intro e
  subst u
  cases b <;> cases c <;> cases h : x t <;> simp

omit [Fintype T] in
theorem collapse (s : Finset T) (x : T → Bool) :
    (mix x (fun t => !x t)).comp (mix (fun _ => false) (bit s)) =
      mix x (fun t => if t ∈ s then !x t else x t) := by
  apply RingHom.ext
  intro p
  simp only [mix,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]
  congr 2
  funext i
  rcases i with i|⟨t,b⟩
  · rfl
  cases b <;> by_cases h : t ∈ s <;> simp [bit,h]

def leftBit (s : Finset T) (i : s → Bool) (t : T) :=
  if h : t ∈ s then i ⟨t,h⟩ else false
def rightBit (s : Finset T) (i : s → Bool) (t : T) :=
  if h : t ∈ s then !i ⟨t,h⟩ else false

omit [Fintype T] in
theorem diagonal_bits (q : (Double T)[X]) (s : Finset T)
    (h : q.map (mix (fun _ => false) (bit s)) ≠ 0) (i : s → Bool) :
    q.map (mix (leftBit s i) (rightBit s i)) ≠ 0 := by
  let x := leftBit s i
  have r : rightBit s i = fun t => if t ∈ s then !x t else x t := by
    funext t
    by_cases h : t ∈ s <;> simp [rightBit,x,leftBit,h]
  rw [r, ← collapse, ← Polynomial.map_map]
  simpa using (Polynomial.map_injective _ (mix_inj x)).ne h

omit [Fintype T] in
theorem off_bits (q : (Double T)[X]) (s : Finset T)
    (h : ∀ u : Finset T, u.card < s.card → q.map (mix (fun _ => false) (bit u)) = 0)
    (i j : s → Bool) (hne : i ≠ j) :
    q.map (mix (leftBit s i) (rightBit s j)) = 0 := by
  let u := s.filter (fun t => leftBit s i t ≠ rightBit s j t)
  have hu : u ⊂ s := by
    refine ⟨filter_subset _ _,fun e => hne (funext fun t => ?_)⟩
    have a := (mem_filter.mp (e t.property)).2
    simpa [leftBit,rightBit,t.property] using a
  let x := leftBit s i
  have r : rightBit s j = fun t => if t ∈ u then !x t else x t := by
    funext t
    simp only [u, mem_filter]
    by_cases h : t ∈ s
    · simp [leftBit,rightBit,x,h]
      cases i ⟨t,h⟩ <;> cases j ⟨t,h⟩ <;> simp
    · simp [leftBit,rightBit,x,h]
  rw [r, ← collapse, ← Polynomial.map_map,h _ (card_lt_card hu), Polynomial.map_zero]

theorem minimal_bits (q : (Double T)[X]) (hne : q ≠ 0) :
    ∃ s : Finset T, q.map (mix (fun _ => false) (bit s)) ≠ 0 ∧
    ∀ u : Finset T, u.card < s.card → q.map (mix (fun _ => false) (bit u)) = 0 := by
  classical
  have e : bit (univ : Finset T) = fun _ => !false := by ext; simp [bit]
  let W := univ.filter (fun s : Finset T => q.map (mix (fun _ => false) (bit s)) ≠ 0)
  have hw : W.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [e]
    simpa using (Polynomial.map_injective _ (mix_inj (fun _ : T => false))).ne hne
  obtain ⟨s,hs,hm⟩ := exists_min_image W Finset.card hw
  refine ⟨s,(mem_filter.mp hs).2,fun u hu => ?_⟩
  by_contra he
  exact hu.not_ge (hm u (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem count_bits (q : (Double T)[X][X]) (b : ℕ) (lo : ∀ c < b, q.coeff c = 0)
    (hp : ∀ t, eval (label t false) (eval (C (label t true-label t false)) q) = 0)
    (s : Finset T) (hs : (q.coeff b).map (mix (fun _ => false) (bit s)) ≠ 0) :
    Fintype.card T - s.card ≤ (q.coeff b).natDegree := by
  let φ := mix (fun _ : T => false) (bit s)
  have hx (t : T) : φ (label t false) = label t false := by
    simp [φ,mix,label]
  have he (t : ↥(sᶜ)) : φ (label t true) = φ (label t false) := by
    rw [hx]
    simp [φ,mix,label,bit,mem_compl.mp t.property]
  have hi : Function.Injective (fun t : ↥(sᶜ) => φ (label t false)) := by
    intro i j e
    simp only [hx] at e
    simpa [label] using MvPolynomial.X_injective e
  by_contra! h
  apply hs
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro t
    exact pair_root q b lo (fun e => by simpa [label] using MvPolynomial.X_injective e)
      (hp t) φ (he t)
  · apply natDegree_map_le.trans_lt
    simpa [card_compl] using h

def side (A : I → (Single T)[X]) (x : T → Bool) (i : I) := (A i).map (put x)
def pairedQ (A B : I → (Single T)[X]) := shiftQ (side A (fun _ => false)) (side B (fun _ => true))

omit [DecidableEq T] [Fintype T] in
theorem paired_coeff (A B : I → (Single T)[X]) (x y : T → Bool) (b : ℕ) :
    ((pairedQ A B).coeff b).map (mix x y) =
      (shiftQ (side A x) (side B y)).coeff b := by
  simp only [pairedQ,shift_coeff,Polynomial.map_sum,Polynomial.map_mul,side,
    ← hasse_map,Polynomial.map_map,put_mix]
  rfl

theorem bits_rank (A B : I → (Single T)[X]) (b : ℕ)
    (lo : ∀ c < b, (pairedQ A B).coeff c = 0) (ne : (pairedQ A B).coeff b ≠ 0)
    (hp : ∀ t, eval (label t false) (eval (C (label t true-label t false)) (pairedQ A B)) = 0) :
    2 ^ (Fintype.card T - ((pairedQ A B).coeff b).natDegree) ≤ Fintype.card I := by
  obtain ⟨s,hs,hm⟩ := minimal_bits _ ne
  have hc := count_bits _ b lo hp s hs
  let L : Matrix (s → Bool) I (Double T)[X][X] :=
    Matrix.of fun i z => C (side A (leftBit s i) z)
  let R : Matrix I (s → Bool) (Double T)[X][X] :=
    Matrix.of fun z j => taylor X ((side B (rightBit s j) z).map C)
  have e (i j : s → Bool) (c : ℕ) : ((L * R) i j).coeff c =
      ((pairedQ A B).coeff c).map (mix (leftBit s i) (rightBit s j)) := by
    rw [paired_coeff]; rfl
  have bound : 2 ^ s.card ≤ Fintype.card I := by
    rw [show 2^s.card = Fintype.card (s → Bool) by simp]
    apply rank_test L R b
    · intro i j c h
      rw [e,lo c h,Polynomial.map_zero]
    · intro i
      rw [e]
      exact diagonal_bits _ _ hs i
    · intro i j h
      rw [e]
      exact off_bits _ _ hm i j h
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) bound

#print axioms bits_rank
end
end Harborth.Even47.Cube
