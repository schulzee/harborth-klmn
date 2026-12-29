import Even47BandSystem

/-! Assemble independent middle and endpoint regions into a drawing.
The two regions have disjoint crossing supports. -/
namespace Harborth.Even47.Band
open Harborth.Upper Harborth.TripArc Harborth.TripArc.Ordinary Harborth.Arc.Disks Filter Topology
noncomputable section

variable {l m n : ℕ} {I : Type} {P : Set Point} {S T : I → Set Point} {k r : I → I → ℕ}

structure Events (P : Set Point) (S : I → Set Point) (k : I → I → ℕ) : Prop where
  closed : ∀ i, IsClosed (S i)
  pair : ∀ i j, i ≠ j →
    (k i j = 0 ∧ ∀ z ∈ S i, z ∈ S j → z ∈ P) ∨
    (k i j = 1 ∧ ∃ y, y ∉ P ∧ y ∈ S i ∧ y ∈ S j ∧ TransverseAt (S i) (S j) y ∧
      ∀ z ∈ S i, z ∈ S j → z ∉ P → z = y)
  triple : ∀ i j q, i ≠ j → j ≠ q → i ≠ q →
    ∀ z ∈ S i, z ∈ S j → z ∈ S q → z ∈ P

lemma extend_hit {i j : I} {y : Point} (_A : Events P S k) (B : Events P T r)
    (ij : i ≠ j) (apart : ∀ i j, i ≠ j → Disjoint (S i) (T j))
    (zero : r i j = 0) (hit : y ∈ S i) (meet : y ∈ S j) (t : TransverseAt (S i) (S j) y)
    (uniq : ∀ z ∈ S i, z ∈ S j → z ∉ P → z = y) :
    TransverseAt (S i ∪ T i) (S j ∪ T j) y ∧
      ∀ z ∈ S i ∪ T i, z ∈ S j ∪ T j → z ∉ P → z = y := by
  have fi : y ∉ T i := Set.disjoint_left.mp (apart j i ij.symm) meet
  have fj : y ∉ T j := Set.disjoint_left.mp (apart i j ij) hit
  constructor
  · obtain ⟨p,q,a,b,c,near⟩ := t
    refine ⟨p,q,a,b,c,?_⟩
    filter_upwards [near,(B.closed i).isOpen_compl.mem_nhds fi,
      (B.closed j).isOpen_compl.mem_nhds fj] with z h m n
    exact ⟨(or_iff_left m).trans h.1,(or_iff_left n).trans h.2⟩
  rintro z (a|a) (b|b) off
  · exact uniq z a b off
  · exact (Set.disjoint_left.mp (apart i j ij) a b).elim
  · exact (Set.disjoint_left.mp (apart j i ij.symm) b a).elim
  rcases B.pair i j ij with h|h
  · exact (off (h.2 z a b)).elim
  omega

theorem Events.combine (A : Events P S k) (B : Events P T r)
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (T j))
    (sparse : ∀ i j, i ≠ j → k i j = 0 ∨ r i j = 0) :
    Events P (fun i => S i ∪ T i) (fun i j => k i j + r i j) := by
  refine ⟨fun i => (A.closed i).union (B.closed i),?_,?_⟩
  · intro i j ij
    have dis := sparse i j ij
    rcases A.pair i j ij with ⟨a,u⟩|⟨a,y,h,m,n,t,s⟩
    · rcases B.pair i j ij with ⟨b,v⟩|⟨b,y,h,m,n,t,s⟩
      · left
        refine ⟨by omega,?_⟩
        rintro z (g|g) (f|f)
        · exact u z g f
        · exact (Set.disjoint_left.mp (apart i j ij) g f).elim
        · exact (Set.disjoint_left.mp (apart j i ij.symm) f g).elim
        exact v z g f
      right
      refine ⟨by omega,y,h,.inr m,.inr n,?_⟩
      rw [Set.union_comm (S i),Set.union_comm (S j)]
      exact extend_hit B A ij (fun p q ne => (apart q p ne.symm).symm) a m n t s
    exact .inr ⟨by omega,y,h,.inl m,.inl n,extend_hit A B ij apart (by omega) m n t s⟩
  intro i j q ij jq iq z zi zj zq
  rcases zi with a|a
  · exact A.triple i j q ij jq iq z a (zj.resolve_right (Set.disjoint_left.mp (apart i j ij) a))
      (zq.resolve_right (Set.disjoint_left.mp (apart i q iq) a))
  exact B.triple i j q ij jq iq z a (zj.resolve_left (Set.disjoint_right.mp (apart j i ij.symm) a))
    (zq.resolve_left (Set.disjoint_right.mp (apart q i iq.symm) a))

#print axioms Events.combine


open Harborth.TripArc.Cut
abbrev Region (l m n : ℕ) := Edge l m n → Set Point
abbrev Cost (l m n : ℕ) := Edge l m n → Edge l m n → ℕ

def NoVertices (pos : Place l m n) (R : Region l m n) : Prop :=
  ∀ e v, v ≠ (Upper.ends e).1 → v ≠ (Upper.ends e).2 → pos v ∉ R e

theorem build {R : Region l m n} {K : Cost l m n} {pos : Place l m n}
    (inj : Function.Injective pos)
    (poly : ∀ e, Polygon (pos (Upper.ends e).1) (pos (Upper.ends e).2) (R e))
    (free : NoVertices pos R) (h : Events (Set.range pos) R K)
    (ind : ∀ i j, ¬ Separate i j → K i j = 0) :
    ∃ D : Drawing l m n, D.asOrdinary.StraightMeetings ∧ ∀ i j, score D i j = K i j := by
  classical
  choose g simple range_eq using fun e => (poly e).path
  have cap (e v) (m : pos v ∈ R e) : v = (Upper.ends e).1 ∨ v = (Upper.ends e).2 := by
    by_contra! k
    exact free e v k.1 k.2 m
  have off {e d} (s : Separate e d) {z} (a : z ∈ R e) (b : z ∈ R d) : z ∉ Set.range pos := by
    rintro ⟨v,rfl⟩
    have i := cap _ v a
    have j := cap _ v b
    unfold Separate at s
    grind
  have diff {i j : Edge l m n} (s : Separate i j) : i ≠ j := by
    rintro rfl
    exact s.1 rfl
  let D : Drawing l m n := {
    pos := pos
    inj := inj
    arc := fun i => g i
    cont := fun i => (g i).continuous
    simple := simple
    start := fun i => (g i).source
    finish := fun i => (g i).target
    noVertex := by
      intro i v a b
      rw [range_eq]
      exact free i v a b
    incident := by
      intro i j ne inc z a b
      rw [range_eq] at a b
      rcases h.pair i j ne with p|p
      · obtain ⟨v,rfl⟩ := p.2 z a b
        exact (cap i v a).imp (congrArg pos) (congrArg pos)
      have := ind i j inc
      omega
    once := by
      intro i j s
      rw [range_eq,range_eq]
      intro z hz w hw
      rcases h.pair i j (diff s) with p|⟨_,y,_,_,_,_,u⟩
      · exact (off s hz.1 hz.2 (p.2 z hz.1 hz.2)).elim
      exact (u _ hz.1 hz.2 (off s hz.1 hz.2)).trans (u _ hw.1 hw.2 (off s hw.1 hw.2)).symm
    noTriple := by
      intro i j k a b c z hi hj hk
      rw [range_eq] at hi hj hk
      exact off a hi hj (h.triple i j k (diff a) (diff b) (diff c) z hi hj hk) }
  have im (i) : Set.range (D.arc i) = R i := range_eq i
  refine ⟨D,?_,?_⟩
  · intro i j ne z m
    have a : z ∈ R i := im i ▸ (show z ∈ Set.range (D.arc i) from m.1.1)
    have b : z ∈ R j := im j ▸ (show z ∈ Set.range (D.arc j) from m.1.2)
    rcases h.pair i j ne with p|⟨_,y,_,_,_,tr,only⟩
    · exact (m.2 (p.2 z a b)).elim
    rw [only z a b m.2]
    change ∃ p q r s, Cross p q r s ∧ ∀ᶠ w in 𝓝 y,
      (w ∈ Set.range (D.arc i) ↔ w ∈ Seg p q) ∧ (w ∈ Set.range (D.arc j) ↔ w ∈ Seg r s)
    rw [im,im]
    exact tr
  intro i j
  unfold score
  by_cases s : Separate i j
  · rcases h.pair i j (diff s) with ⟨p,m⟩|⟨p,y,_,a,b,_⟩
    · rw [if_neg,p]
      intro hit
      obtain ⟨z,a,b⟩ := Set.not_disjoint_iff.mp hit.2
      rw [im] at a b
      exact off s a b (m z a b)
    rw [if_pos,p]
    refine ⟨s,Set.not_disjoint_iff.mpr ?_⟩
    rw [im,im]
    exact ⟨y,a,b⟩
  rw [if_neg (show ¬ hits D i j from fun h => s h.1),ind i j s]

#print axioms build
end
end Harborth.Even47.Band
