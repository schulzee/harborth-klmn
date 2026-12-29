import Even47ParityDrawing

/-! Theorem 2 without an ordering condition on the input sizes. Ordinary.cr is
represented by TripArc.cr, which Ordinary.minimum_all identifies with the
minimum cost of all ordinary drawings. Upper.rectilinear uses straight segments. -/
namespace Harborth.Even47.Parity
open Harborth.MainConjecture Harborth.TripArc Filter
noncomputable section
variable {l m n x y M : ℕ}

def largest (l m n : ℕ) := max l (max m n)

theorem sorted_sizes (a : 0 < l) (b : 0 < m) (c : 0 < n) :
    ∃ x y, 0 < x ∧ x ≤ y ∧ y ≤ largest l m n ∧ Reorder x y (largest l m n) l m n := by
  unfold largest
  rcases le_total l m with p|p
  · rcases le_total m n with q|q
    · exact ⟨l,m,a,p,by omega,by simp [Reorder,max_eq_right q,max_eq_right (p.trans q)]⟩
    rcases le_total l n with r|r
    · exact ⟨l,n,a,r,by omega,by simp [Reorder,max_eq_left q,max_eq_right p]⟩
    exact ⟨n,l,c,r,by omega,by simp [Reorder,max_eq_left q,max_eq_right p]⟩
  rcases le_total l n with q|q
  · exact ⟨m,l,b,p,by omega,by simp [Reorder,max_eq_right (p.trans q),max_eq_right q]⟩
  rcases le_total m n with r|r
  · exact ⟨m,n,b,r,by omega,by simp [Reorder,max_eq_right r,max_eq_left q]⟩
  exact ⟨n,m,c,r,by omega,by simp [Reorder,max_eq_left r,max_eq_left p]⟩

theorem reorder_pair {i j k : ℕ} (p : Reorder x y M l m n) (q : Reorder x y M i j k) :
    Reorder l m n i j k := by
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [Reorder]

def Interval (l m n : ℕ) : Prop :=
  (∃ i j k, Reorder l m n i j k ∧ Ordered i j k ∧
    16*(H l m n:ℤ) ≤ 16*(cr l m n:ℤ)+loss16 i j k ∧
    loss16 i j k ≤ 16*(largest l m n:ℤ)^2) ∧
  H l m n ≤ cr l m n + (largest l m n)^2 ∧
  cr l m n ≤ Upper.rectilinear l m n ∧ Upper.rectilinear l m n ≤ H l m n

theorem interval_of_even (copies : LocalCopy Realized) (even : T1)
    (a : 0 < l) (b : 0 < m) (c : 0 < n) : Interval l m n := by
  obtain ⟨x,y,hx,xy,ym,p⟩ := sorted_sizes a b c
  obtain ⟨⟨i,j,k,q,o,s,t⟩,u,_⟩ := all_parities (drawing_inputs copies even hx xy ym)
  unfold Interval
  refine ⟨?_,?_,cr_le_rectilinear ..,Upper.rectilinear_le ..⟩
  · rw [reorder_H p, cr_reorder p]
    exact ⟨i,j,k,reorder_pair p q,o,s,t⟩
  rw [reorder_H p, cr_reorder p]
  exact u

theorem relative (copies : LocalCopy Realized) (even : T1)
    (a : 0 < l) (b : 0 < m) (c : 0 < n) (hp : 0 < H l m n) (k : ℕ)
    (big : cutoff k ≤ largest l m n) :
    k*H l m n ≤ k*cr l m n + H l m n := by
  obtain ⟨x,y,hx,xy,ym,p⟩ := sorted_sizes a b c
  have h := (interval_of_even copies even a b c).2.1
  rw [reorder_H p,cr_reorder p] at h ⊢
  rw [reorder_H p] at hp
  exact uniform_bound k xy ym hp big h (bipartite_lower ..)

def Ratios : Prop :=
  ∀ {ι : Type} {f : Filter ι} (l m n : ι → ℕ),
    Tendsto (fun i => largest (l i) (m i) (n i)) f atTop →
    (∀ᶠ i in f, 0 < l i ∧ 0 < m i ∧ 0 < n i ∧ 0 < H (l i) (m i) (n i)) →
    Tendsto (fun i => (cr (l i) (m i) (n i):ℝ)/H (l i) (m i) (n i)) f (nhds 1) ∧
    Tendsto (fun i => (Upper.rectilinear (l i) (m i) (n i):ℝ)/H (l i) (m i) (n i)) f (nhds 1)

theorem ratios_of_even (copies : LocalCopy Realized) (even : T1) : Ratios := by
  intro ι f l m n grow sizes
  have hp := sizes.mono (fun _ h => h.2.2.2)
  constructor <;> apply ratio _ _ _ grow hp <;> intro k <;>
    filter_upwards [sizes] with i hi <;> intro big <;>
    have h := relative copies even hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 k big
  · exact ⟨h,cr_le_H ..⟩
  exact ⟨h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (cr_le_rectilinear ..)) _),
    Upper.rectilinear_le ..⟩

def T2 : Prop := (∀ l m n : ℕ, 0 < l → 0 < m → 0 < n → Interval l m n) ∧ Ratios

theorem theorem_two (copies : LocalCopy Realized) (even : T1) : T2 :=
  ⟨fun _ _ _ => interval_of_even copies even,ratios_of_even copies even⟩

theorem both_theorems (copies : LocalCopy Realized) (bridge : GridBridge) (grid : OneGrid) :
    T1 ∧ T2 := by
  have even := theorem_one copies bridge grid
  exact ⟨even,theorem_two copies even⟩

#print axioms interval_of_even
#print axioms ratios_of_even
#print axioms theorem_two
#print axioms both_theorems
end
end Harborth.Even47.Parity
