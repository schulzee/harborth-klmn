import Published567RadialPaths
import UpperSegments

/-! §2. Chords inside a round disk. The removed subarc may
leave and re-enter this disk inside a larger region. -/
namespace Harborth.Arc.Disks
open Harborth.Upper Harborth.EvenStage.RealTierGeometry
noncomputable section

def square (c z : Point) := (z.1-c.1)^2+(z.2-c.2)^2
def disk (c : Point) (r : ℝ) : Set Point := {z | square c z < r^2}

variable {p q x y c : Point} {r : ℝ}

lemma interior_chord (a : square c p = r^2) (b : square c q = r^2)
    (ne : p ≠ q) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    Upper.line p q t ∈ disk c r := by
  have pos : 0 < square p q := by
    unfold square
    by_cases h : q.1 = p.1
    · have k : q.2 ≠ p.2 := fun k => ne (Prod.ext h k).symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr k))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  have e : square c (Upper.line p q t) =
      (1-t)*square c p+t*square c q - (1-t)*t*square p q := by
    simp only [square,Upper.line]; ring
  change square c _ < _
  rw [e,a,b]
  linarith [mul_pos (mul_pos (sub_pos.mpr hi) lo) pos]

lemma segment_line {z : Point} : z ∈ _root_.segment ℝ p q ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Upper.line p q t = z := by
  rw [segment_eq_image']
  have eq (t : ℝ) : p + t • (q-p) = Upper.line p q t := by
    ext <;> simp [Upper.line] <;> ring
  simp only [Set.mem_image,Set.mem_Icc,eq,and_assoc]

lemma unique_chord (alt : Cross p q x y) :
    ∃ z, (_root_.segment ℝ p q ∩ _root_.segment ℝ x y) = {z} ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Upper.line p q t = z := by
  obtain ⟨t,u,ht,lt,hu,lu,e⟩ := alt.meet
  refine ⟨Upper.line p q t,?_,t,ht,lt,rfl⟩
  ext z
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨v,_,_,rfl⟩ := segment_line.mp a
    obtain ⟨w,_,_,h⟩ := segment_line.mp b
    have a := det_self x y u
    have b := det_self x y w
    rw [← e,det_line] at a
    rw [h,det_line] at b
    have eq : v = t := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (v-t)*(det x y p - det x y q) = 0 by
        linear_combination a-b)).resolve_right
      exact (quotient_open alt.1).2
    rw [eq];rfl
  · rintro rfl
    exact ⟨segment_line.mpr ⟨t,ht.le,lt.le,rfl⟩,segment_line.mpr ⟨u,hu.le,lu.le,e.symm⟩⟩

structure Window (g : unitInterval → Point) (c : Point) (r : ℝ) (U : Set Point) where
  a : unitInterval
  b : unitInterval
  lo : 0 < a
  lt : a < b
  hi : b < 1
  entry : square c (g a) = r^2
  exit : square c (g b) = r^2
  tails : ∀ t, g t ∈ disk c r → a < t ∧ t < b
  localize : ∀ t, a < t → t < b → g t ∈ U

namespace Window
variable {U : Set Point}
variable {g : unitInterval → Point} (P : Window g c r U)

def chord (P : Window g c r U) := _root_.segment ℝ (g P.a) (g P.b)
def replace (P : Window g c r U) :=
  (g '' Set.Icc 0 P.a ∪ P.chord) ∪ g '' Set.Icc P.b 1

lemma boundary (inj : Function.Injective g) {z : Point} (h : z ∈ P.chord)
    (off : z ∉ disk c r) : z = g P.a ∨ z = g P.b := by
  obtain ⟨t,lo,hi,rfl⟩ := segment_line.mp h
  rcases lo.eq_or_lt with e|l
  · left; rw [← e]; simp [Upper.line]
  rcases hi.eq_or_lt with e|u
  · right; rw [e]; simp [Upper.line]
  exact (off (interior_chord P.entry P.exit (inj.ne P.lt.ne) l u)).elim

lemma original (inj : Function.Injective g) {z : Point} (off : z ∉ disk c r) :
    z ∈ P.replace → z ∈ Set.range g := by
  · rintro ((⟨u,_,h⟩|a)|⟨v,_,k⟩)
    · exact ⟨_,h⟩
    · rcases P.boundary inj a off with e|e <;> exact ⟨_,e.symm⟩
    · exact ⟨_,k⟩

lemma outside (inj : Function.Injective g) (sub : disk c r ⊆ U) {z : Point} (off : z ∉ U) :
    z ∈ P.replace ↔ z ∈ Set.range g := by
  refine ⟨P.original inj (fun h => off (sub h)),?_⟩
  rintro ⟨u,rfl⟩
  by_cases e : u ≤ P.a
  · exact Or.inl (Or.inl ⟨u,⟨unitInterval.nonneg _,e⟩,rfl⟩)
  exact Or.inr ⟨u,⟨le_of_not_gt (fun h => off (P.localize u (lt_of_not_ge e) h)),
    unitInterval.le_one _⟩,rfl⟩

lemma within {z : Point} (inside : z ∈ disk c r) :
    z ∈ P.replace ↔ z ∈ P.chord := by
  refine ⟨?_,fun h => Or.inl (Or.inr h)⟩
  rintro ((⟨u,h,rfl⟩|a)|⟨u,h,rfl⟩)
  · exact ((P.tails u inside).1.not_ge h.2).elim
  · exact a
  · exact ((P.tails u inside).2.not_ge h.1).elim

lemma path (cont : Continuous g) (inj : Function.Injective g) :
    Collar.Arc (g 0) (g 1) P.replace := by
  refine ((piece cont inj P.lo).trans (line (inj.ne P.lt.ne)) ?_).trans (piece cont inj P.hi) ?_
  · rintro _ ⟨u,hu,rfl⟩ a
    have out : g u ∉ disk c r := fun h => (P.tails _ h).1.not_ge hu.2
    exact (P.boundary inj a out).resolve_right (inj.ne (hu.2.trans_lt P.lt).ne)

  · rintro z (⟨u,hu,e⟩|a) ⟨v,hv,rfl⟩
    · have := inj e
      exact ((hu.2.trans_lt (P.lt.trans_le hv.1)).ne this).elim
    have out : g v ∉ disk c r := fun h => (P.tails _ h).2.not_ge hv.1
    exact (P.boundary inj a out).resolve_left (inj.ne (P.lt.trans_le hv.1).ne')

end Window

structure Passage (g : unitInterval → Point) (c : Point) (r : ℝ) where
  a : unitInterval
  b : unitInterval
  lo : 0 < a
  lt : a < b
  hi : b < 1
  entry : square c (g a) = r^2
  exit : square c (g b) = r^2
  inside : ∀ t, g t ∈ disk c r ↔ a < t ∧ t < b

namespace Passage
variable {g : unitInterval → Point} (P : Passage g c r)

def window (P : Passage g c r) : Window g c r (disk c r) :=
  ⟨P.a,P.b,P.lo,P.lt,P.hi,P.entry,P.exit,fun t => (P.inside t).mp,
    fun t l h => (P.inside t).mpr ⟨l,h⟩⟩

def chord (P : Passage g c r) := P.window.chord
def replace (P : Passage g c r) := P.window.replace

lemma boundary (inj : Function.Injective g) {z : Point} (h : z ∈ P.chord)
    (off : z ∉ disk c r) : z = g P.a ∨ z = g P.b := P.window.boundary inj h off

lemma outside (inj : Function.Injective g) {z : Point} (off : z ∉ disk c r) :
    z ∈ P.replace ↔ z ∈ Set.range g := P.window.outside inj (Set.Subset.refl _) off

lemma within {z : Point} (inside : z ∈ disk c r) :
    z ∈ P.replace ↔ z ∈ P.chord := P.window.within inside

lemma path (cont : Continuous g) (inj : Function.Injective g) :
    Collar.Arc (g 0) (g 1) P.replace := P.window.path cont inj

#print axioms path
#print axioms unique_chord
end Passage
end
end Harborth.Arc.Disks
