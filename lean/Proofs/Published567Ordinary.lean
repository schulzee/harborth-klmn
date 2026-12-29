import Published567RadialPaths
import TripStarsHalf

/-! §2. A continuous drawing before normalization. Count all meetings
away from vertices, with no restriction on incidence or multiplicity.
The vertex replacement does not require transversality. -/
namespace Harborth.TripArc
open Harborth.Upper Harborth.Arc.Disks
open scoped Classical
noncomputable section
variable {l m n : ℕ}

structure Ordinary (l m n : ℕ) where
  pos : Place l m n
  inj : Function.Injective pos
  arc : Edge l m n → unitInterval → Point
  cont : ∀ e, Continuous (arc e)
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e 0 = pos (ends e).1
  finish : ∀ e, arc e 1 = pos (ends e).2
  noVertex : ∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 → pos v ∉ Set.range (arc e)

  finite : ∀ e d, e ≠ d → (Set.range (arc e) ∩ Set.range (arc d)).Finite
  noTriple : ∀ e d g, e ≠ d → d ≠ g → e ≠ g →
    ∀ z, z ∉ Set.range pos → z ∈ Set.range (arc e) → z ∈ Set.range (arc d) →
      z ∉ Set.range (arc g)

namespace Ordinary
open Dart
variable (D : Ordinary l m n)

def meetings (e d : Edge l m n) :=
  (Set.range (D.arc e) ∩ Set.range (D.arc d)) \ Set.range D.pos

def cost := (∑ e, ∑ d, if e=d then 0 else (D.meetings e d).ncard) / 2

def half (e : H l m n) (u : unitInterval) := D.arc (edge e) (param e u)


theorem contHalf (e : H l m n) : Continuous (half D e) := by
  have c : Continuous mid := Continuous.subtype_mk (by fun_prop) _
  apply (D.cont _).comp (show Continuous (param e) from ?_)
  unfold param
  split_ifs <;> first | exact c | exact unitInterval.continuous_symm.comp c

theorem beginHalf (e : H l m n) : half D e 0 = D.pos (src e) := by
  have z : mid 0 = 0 := by ext; simp [mid]
  rcases ends_edge e with h|h <;> simp [half,param,h, (ne e).symm,z,D.start,D.finish]

theorem endHalf (e : H l m n) : half D e 1 = D.arc (edge e) (mid 1) := by
  have z : unitInterval.symm (mid 1) = mid 1 := by
    apply Subtype.ext
    change 1 - (1:ℝ)/2 = 1/2
    norm_num
  simp [half,param,z]

theorem half_vertex (e : H l m n) (v : V l m n) (t : unitInterval)
    (h : half D e t = D.pos v) : v = src e ∧ t = 0 := by
  have right : mid t ≠ 1 := by
    intro e
    have a := congrArg Subtype.val e
    change (t:ℝ)/2 = 1 at a
    linarith [t.property.2]
  have left : mid t = 0 → t = 0 := by
    intro e
    have a := congrArg Subtype.val e
    apply Subtype.ext
    change (t:ℝ)/2 = 0 at a
    change (t:ℝ) = 0
    linarith
  have mem : D.pos v ∈ Set.range (D.arc (edge e)) := ⟨param e t,h⟩
  have cases' : v = (ends (edge e)).1 ∨ v = (ends (edge e)).2 := by
    by_contra! bad
    exact D.noVertex _ _ bad.1 bad.2 mem
  unfold half param at h
  rcases ends_edge e with u|u
  · rw [u] at cases' h
    simp only [if_true] at h
    rcases cases' with rfl|rfl
    · exact ⟨rfl, left (D.simple _ (h.trans ((D.start _).trans (congrArg D.pos (congrArg Prod.fst u))).symm))⟩
    · exact (right (D.simple _ (h.trans ((D.finish _).trans (congrArg D.pos (congrArg Prod.snd u))).symm))).elim
  · rw [u] at cases' h
    rw [if_neg (ne e).symm] at h
    rcases cases' with rfl|rfl
    · have a := D.simple _ (h.trans ((D.start _).trans (congrArg D.pos (congrArg Prod.fst u))).symm)
      exact (right (unitInterval.symm_bijective.injective (a.trans unitInterval.symm_one.symm))).elim
    · have a := D.simple _ (h.trans ((D.finish _).trans (congrArg D.pos (congrArg Prod.snd u))).symm)
      exact ⟨rfl,left (unitInterval.symm_bijective.injective (a.trans unitInterval.symm_zero.symm))⟩


theorem half_inj (e : H l m n) : Function.Injective (D.half e) := by
  intro u v eq
  have k := D.simple (edge e) eq
  have m : mid u = mid v := by
    unfold param at k
    split at k
    · exact k
    · exact unitInterval.symm_involutive.injective k
  exact Subtype.ext (div_left_inj' (by norm_num : (2:ℝ) ≠ 0) |>.mp (congrArg Subtype.val m))

lemma opposite {e d : H l m n} (ne : e ≠ d) (same : edge e = edge d) :
    d = flip e := by
  have h := ends_edge d
  rw [← same] at h
  rcases ends_edge e with a|a <;> rw [a] at h <;> rcases h with x|x
  · exact (ne (Subtype.ext x)).elim
  · exact Subtype.ext (congrArg Prod.swap x.symm)
  · exact Subtype.ext x.symm
  · exact (ne (Subtype.ext (congrArg Prod.swap x))).elim

lemma common {e d : H l m n} (ne : e ≠ d) (same : edge e = edge d)
    {z} (x : z ∈ Set.range (D.half e)) (y : z ∈ Set.range (D.half d)) :
    z = D.half e 1 := by
  obtain ⟨u,rfl⟩ := x
  obtain ⟨v,eq⟩ := y
  rw [opposite ne same,half,edge_flip,half] at eq
  have h := D.simple _ eq
  have t : u = 1 := by
    apply Subtype.ext
    have z := congrArg Subtype.val h
    rcases ends_edge e with a|a <;>
      simp [param,a,mid,(Dart.ne e).symm,Dart.ne e] at z <;>
      change (u:ℝ) = 1 <;> linarith [u.property.2,v.property.2]
  rw [t]

theorem arms : Arms D.half := by
  refine ⟨D.contHalf,D.half_inj,?_,?_⟩
  · intro e d u eq
    rw [D.beginHalf] at eq
    exact (D.half_vertex e _ _ eq).2
  intro e d ne
  by_cases same : edge e = edge d
  · exact (Set.finite_singleton (D.half e 1)).subset fun _ hz =>
      D.common ne same hz.1 hz.2
  refine (D.finite _ _ same).subset ?_
  rintro _ ⟨⟨u,rfl⟩,⟨v,eq⟩⟩
  exact ⟨⟨param e u,rfl⟩,⟨param d v,eq⟩⟩

lemma cover (e : Edge l m n) :
    Set.range (D.arc e) = Set.range (D.half (forward e)) ∪ Set.range (D.half (flip (forward e))) := by
  have h : (ends e).1 ≠ (ends e).2 := (Dart.ne (forward e))
  have a (u) : D.half (forward e) u = D.arc e (mid u) := by
    simp only [half,param,edge_forward,show src (forward e) = (ends e).1 from rfl,if_true]
  have b (u) : D.half (flip (forward e)) u = D.arc e (unitInterval.symm (mid u)) := by
    simp only [half,param,edge_flip,edge_forward,src_flip,show dst (forward e) = (ends e).2 from rfl,if_neg h]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    by_cases c : (u:ℝ) ≤ 1/2
    · left
      refine ⟨⟨2*u.val,by constructor <;> linarith [u.property.1]⟩,?_⟩
      rw [a]; congr 1; apply Subtype.ext; simp [mid]
    right
    refine ⟨⟨2*(1-u.val),by constructor <;> linarith [u.property.2]⟩,?_⟩
    rw [b]; congr 1; apply Subtype.ext; simp [mid]
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact ⟨_,(a u).symm⟩
    · exact ⟨_,(b u).symm⟩

#print axioms arms
#print axioms cover
end Ordinary
end
end Harborth.TripArc
