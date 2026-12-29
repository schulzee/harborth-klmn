import NineWordDefs
namespace Harborth.EvenStage.Nine.Words
open Finset
variable {A B C D X Z : Word} {i j k : Ix}

structure Fork (Z A B C : Word) (i j k : Ix) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  a : Ray Z A i
  b : Ray Z B j
  c : Ray Z C k

structure Near (A B C X : Word) : Prop where
  a : (differ X A).card ≤ 2
  b : (differ X B).card ≤ 2
  c : (differ X C).card ≤ 2

structure Fourth (Z A B C D : Word) (i j k : Ix) : Prop where
  a : D i = A i
  b : D j = B j
  c : D k = C k
  rest : ∀ t, t ≠ i → t ≠ j → t ≠ k → D t = Z t

lemma Fork.far (f : Fork Z A B C i j k) (h : Near A B C X)
    (big : 2 ≤ (differ X Z).card) : Fourth Z A B C X i j k := by
  have x := off f.a h.a big
  have y := off f.b h.b big
  have z := off f.c h.c big
  have ha := cover h.a f.jk (by rw [f.a.2 _ f.ij.symm]; exact y)
    (by rw [f.a.2 _ f.ik.symm]; exact z)
  have hb := cover h.b f.ik (by rw [f.b.2 _ f.ij]; exact x)
    (by rw [f.b.2 _ f.jk.symm]; exact z)
  have hc := cover h.c f.ij (by rw [f.c.2 _ f.ik]; exact x)
    (by rw [f.c.2 _ f.jk]; exact y)
  exact ⟨ha i f.ij f.ik,hb j f.ij.symm f.jk,hc k f.ik.symm f.jk.symm,
    fun t a b c => (ha t b c).trans (f.a.2 t a)⟩

lemma small_ray (h : (differ X Z).card ≤ 1) (r : Ray Z A i) (e : X i = A i) :
    X = A := by
  have m : i ∈ differ X Z := mem_differ.mpr (by rw [e]; exact r.1)
  funext t
  by_cases a : t = i
  · subst t; exact e
  rw [r.2 t a]
  by_contra ne
  exact a (card_le_one.mp h _ (mem_differ.mpr ne) _ m)

lemma classify (f : Fork Z A B C i j k) (d : Fourth Z A B C D i j k)
    (h : Near A B C X) (xd : (differ X D).card ≤ 2) :
    X = A ∨ X = B ∨ X = C ∨ X = D := by
  by_cases sm : (differ X Z).card ≤ 1
  · by_cases x : X i = A i
    · exact .inl (small_ray sm f.a x)
    by_cases y : X j = B j
    · exact .inr (.inl (small_ray sm f.b y))
    have e := cover xd f.ij (by rw [d.a]; exact x) (by rw [d.b]; exact y)
      k f.ik.symm f.jk.symm
    exact .inr (.inr (.inl (small_ray sm f.c (e.trans d.c))))
  right; right; right
  have z := f.far h (by omega)
  funext t
  by_cases a : t = i
  · subst t; rw [z.a,d.a]
  by_cases b : t = j
  · subst t; rw [z.b,d.b]
  by_cases c : t = k
  · subst t; rw [z.c,d.c]
  rw [z.rest _ a b c,d.rest _ a b c]

def Four (A B C D X : Word) := X = A ∨ X = B ∨ X = C ∨ X = D

private lemma split_letter {Y W : Word} {t : Ix}
    (x : Four A B C D X) (y : Four A B C D Y) (w : Four A B C D W)
    (xy : X ≠ Y) (xw : X ≠ W) (yw : Y ≠ W)
    (ab : A t ≠ B t) (ac : A t ≠ C t) (db : D t ≠ B t) (dc : D t ≠ C t) :
    t ∈ differ X Y ∪ differ X W := by
  simp only [mem_union,mem_differ]
  unfold Four at *
  grind

lemma triple_dist {Y W : Word} (f : Fork Z A B C i j k) (d : Fourth Z A B C D i j k)
    (x : Four A B C D X) (y : Four A B C D Y) (w : Four A B C D W)
    (xy : X ≠ Y) (xw : X ≠ W) (yw : Y ≠ W) :
    3 ≤ (differ X Y ∪ differ X W).card := by
  have sub : ({i,j,k} : Finset Ix) ⊆ differ X Y ∪ differ X W := by
    simp only [insert_subset_iff,singleton_subset_iff]
    refine ⟨split_letter x y w xy xw yw ?_ ?_ ?_ ?_,?_,?_⟩
    · rw [f.b.2 _ f.ij]; exact f.a.1
    · rw [f.c.2 _ f.ik]; exact f.a.1
    · rw [d.a,f.b.2 _ f.ij]; exact f.a.1
    · rw [d.a,f.c.2 _ f.ik]; exact f.a.1
    · have sw : ∀ {U}, Four A B C D U → Four B A C D U := by intro U; unfold Four; tauto
      apply split_letter (sw x) (sw y) (sw w) xy xw yw
      · rw [f.a.2 _ f.ij.symm]; exact f.b.1
      · rw [f.c.2 _ f.jk]; exact f.b.1
      · rw [d.b,f.a.2 _ f.ij.symm]; exact f.b.1
      · rw [d.b,f.c.2 _ f.jk]; exact f.b.1
    · have sw : ∀ {U}, Four A B C D U → Four C A B D U := by intro U; unfold Four; tauto
      apply split_letter (sw x) (sw y) (sw w) xy xw yw
      · rw [f.a.2 _ f.ik.symm]; exact f.c.1
      · rw [f.b.2 _ f.jk.symm]; exact f.c.1
      · rw [d.c,f.a.2 _ f.ik.symm]; exact f.c.1
      · rw [d.c,f.b.2 _ f.jk.symm]; exact f.c.1
  simpa [f.ij,f.ik,f.jk] using card_le_card sub
end Harborth.EvenStage.Nine.Words
