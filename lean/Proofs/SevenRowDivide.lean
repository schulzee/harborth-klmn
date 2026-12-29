import SevenRowSlice
import SevenRowDefs
import SpokeAlternation

namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Extract Finset
noncomputable section
variable {K : Type} [Field K] {d i : ℕ}

def toBox (A : Raw K d) : Box K (d+2) (3+2) := fun f g e h => A (f,e) (g,h)

lemma raw_box (A : Raw K d) (u s v y : K) :
    rawEval A u s v y = Extract.val (toBox A) u s v y := by
  simp only [rawEval,Extract.val,toBox,Fintype.sum_prod_type,term]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun e _ => sum_congr rfl fun h _ => by ring

def spread (J : Coeff K 3 d 2) : Raw K d := fun p q =>
  ∑ t, ((if p=t.val.1 ∧ q=t.val.2 then J t else 0) +
    (if q=t.val.1 ∧ p=t.val.2 then J t else 0))

lemma spread_sym (J : Coeff K 3 d 2) : Symm (toBox (spread J)) := by
  intro f g e h
  exact sum_congr rfl fun _ _ => add_comm _ _

lemma spread_cap {J : Coeff K 3 d 2} (cap : CapsAt i J) : CapsAtRaw i (spread J) := by
  intro p q ne
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero ne
  by_cases h : J t = 0
  · simp [h] at ht
  have c := cap t h
  unfold capSlot at *
  split_ifs at ht <;> first | contradiction | grind

lemma spread_eval [CharP K 2] (J : Coeff K 3 d 2) (u s v y : K) :
    Extract.val (toBox (spread J)) u s v y = eval J u s v y := by
  rw [← raw_box]
  simp only [rawEval,spread,sum_mul,add_mul]
  conv_lhs => arg 2; ext p; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [sum_add_distrib,ite_and,alt,CharTwo.sub_eq_add,mul_add,mul_assoc]

theorem row_divide [Infinite K] [CharP K 2] (_hd : 3 ≤ d) {J : Coeff K 3 d 2} {i : ℕ}
    (cap : CapsAt i J) (zero : ∀ x s y, eval J x s y s = 0) :
    ∃ W : Raw K d, (∀ x s y t, eval J x s y t = (s+t)*rawEval W x s y t) ∧
      CapsAtRaw (i+1) W ∧ (∀ p q, W p q = W q p) := by
  obtain ⟨B,hB,reach⟩ := row_slice (A:=toBox (spread J)) (by
    intro x s y; rw [spread_eval,zero])
  let W : Raw K d := fun p q => B p.1 q.1 p.2 q.2
  refine ⟨W,?_,?_,fun p q => row_symm (spread_sym J) hB p.1 q.1 p.2 q.2⟩
  · intro x s y t; rw [← spread_eval,hB,raw_box]; rfl
  rintro ⟨f,e⟩ ⟨g,h⟩ ne
  obtain ⟨⟨r,t,hr,_,a⟩,⟨k,l,hl,_,b⟩⟩ := reach f g e h ne
  have c := spread_cap cap (f,r) (g,t) a
  have c' := spread_cap cap (f,k) (g,l) b
  simp only [capSlot] at *
  omega

private def ordered (n : ℕ) : Tournament (Fin n) where
  adj p q := if p < q then 1 else 0
  irrefl _ := by simp
  complete p q ne := by
    rcases lt_or_gt_of_ne ne with t|t <;> simp [t,t.asymm]

theorem row_recover [Infinite K] [CharP K 2] {W : Raw K d} {i : ℕ}
    (sy : ∀ p q, W p q = W q p) (cap : CapsAtRaw i W) (z : ∀ x s, rawEval W x s x s = 0) :
    ∃ J : Coeff K 3 d 2, CapsAt i J ∧ eval J = rawEval W := by
  have hs : Symm (toBox W) := fun _ _ _ _ => sy _ _
  have sup : Support 3 d 2 (toBox W) := by
    intro f g e h ne
    have c := cap (f,e) (g,h) ne
    simp only [capSlot,orig,caps] at *
    omega
  have emb (k : ℕ) : Function.Injective (fun i : Fin k => Infinite.natEmbedding K i.val) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have diag (f : Fin (d+2)) (e : Fin (3+2)) : toBox W f f e e = 0 := by
    refine Tri.diagonal_coeff (emb (d+2)) (f:=fun p q => toBox W p q e e)
      (fun p q => hs p q e e) (ordered _) ?_ f
    intro u
    change traceCol (toBox W) u e e = 0
    refine Tri.diagonal_coeff (emb (3+2)) (trace_sym hs u) (ordered _) ?_ e
    intro s
    rw [trace_val,←raw_box,z]
  refine ⟨takeCoeff (toBox W),fun t ne => cap _ _ ne,?_⟩
  funext u s v y
  rw [take_eval hs sup diag,raw_box]

private lemma no_swap (t u : Atom 3 d 2) :
    ¬ (t.val.2 = u.val.1 ∧ t.val.1 = u.val.2) := by
  rintro ⟨h,k⟩
  have a := t.property.1
  have b := u.property.1
  rw [h,k] at a
  omega

theorem row_expand [CharP K 2] {J : Coeff K 3 d 2} (cap : CapsAt i J) :
    ∃ W : Raw K d, CapsAtRaw i W ∧ (∀ p q, W p q = W q p) ∧
      eval J = rawEval W ∧ (W = 0 → J = 0) := by
  refine ⟨spread J,spread_cap cap,fun p q => spread_sym J p.1 q.1 p.2 q.2,?_,?_⟩
  · funext u s v y
    rw [raw_box,spread_eval]
  intro z
  funext t
  have eq : spread J t.val.1 t.val.2 = J t := by
    unfold spread
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · rw [if_pos ⟨rfl,rfl⟩,if_neg (no_swap t t),add_zero]
    intro u _ ne
    have h : ¬ (t.val.1 = u.val.1 ∧ t.val.2 = u.val.2) :=
      fun a => ne (Subtype.ext (Prod.ext a.1 a.2).symm)
    rw [if_neg h,if_neg (no_swap t u),zero_add]
  rw [← eq,z]
  rfl

#print axioms row_expand
#print axioms row_divide
#print axioms row_recover
end
end Harborth.BasePaper.Spoke.Seven
