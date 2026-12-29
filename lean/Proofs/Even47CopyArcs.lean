import Even47ParityDrawing

/-! L5.1. Cut the circle at an arbitrary gap. Even the nonwrapping
windows suffice: the first and last windows omit at most one position. -/
namespace Harborth.Even47.Copy
open Finset Harborth.MainConjecture Harborth.Even47.Parity

def window (L : Finset ℕ) (i q : ℕ) := (L ∩ Ico i (i+q)).card

lemma adjacent (L : Finset ℕ) (i q : ℕ) :
    window L i q ≤ window L (i+1) q + 1 ∧ window L (i+1) q ≤ window L i q + 1 := by
  constructor
  · apply le_trans _ (card_insert_le i (L ∩ Ico (i+1) (i+1+q)))
    apply card_le_card
    intro j h
    simp at h
    simp [h.1]
    omega
  · apply le_trans _ (card_insert_le (i+q) (L ∩ Ico i (i+q)))
    apply card_le_card
    intro j h
    simp at h
    simp [h.1]
    omega

lemma intermediate (L : Finset ℕ) (q k d : ℕ)
    (h : (window L 0 q ≤ k ∧ k ≤ window L d q) ∨
      (window L d q ≤ k ∧ k ≤ window L 0 q)) :
    ∃ i ≤ d, window L i q = k := by
  induction d with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ d ih =>
    by_cases e : window L (d+1) q = k
    · exact ⟨_,le_rfl,e⟩
    obtain ⟨i,hi,a⟩ := ih (by have := adjacent L d q; omega)
    exact ⟨i,by omega,a⟩

lemma bracket {L : Finset ℕ} {N : ℕ} (h : L ⊆ range N) :
    ∃ i, i + N/2 ≤ N ∧ window L i (N/2) = L.card/2 := by
  let q := N/2
  let d := N-q
  have sq : q ≤ d := by unfold d q; omega
  have sd : d+q = N := by unfold d q; omega
  have dq : d ≤ q+1 := by unfold d q; omega
  let X := L ∩ Ico 0 (0+q)
  let Y := L ∩ Ico d (d+q)
  have dis : Disjoint X Y := by
    rw [disjoint_left]
    intro j hx hy
    simp [X,Y] at hx hy
    omega
  have lo : L ⊆ insert q (X ∪ Y) := by
    intro j hj
    have a := mem_range.mp (h hj)
    simp [X,Y,hj]
    omega
  have hi : X ∪ Y ⊆ L := union_subset inter_subset_left inter_subset_left
  have a := (card_le_card lo).trans (card_insert_le q _)
  have b := card_le_card hi
  rw [card_union_of_disjoint dis] at a b
  obtain ⟨i,hi',e⟩ := intermediate L q (L.card/2) d (by
    change (X.card ≤ _ ∧ _ ≤ Y.card) ∨ (Y.card ≤ _ ∧ _ ≤ X.card)
    omega)
  exact ⟨i,show i+q ≤ N by omega,e⟩

lemma pair_total (n : ℕ) :
    (n/2).choose 2 + (n-n/2).choose 2 = z n := by
  have two (a : ℕ) : 2*a.choose 2 = a*(a-1) := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel']
    cases a with
    | zero => simp
    | succ a =>
      rw [Nat.succ_sub_one,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
      rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with e|e
      · simp [e]
      rw [e,show a.succ%2 = 0 by omega]
  have h := two (n/2)
  have g := two (n-n/2)
  unfold z
  by_cases hn : n = 0
  · subst n; decide
  by_cases e : n = 2*(n/2)
  · rw [show n-n/2 = n/2 by omega, show (n-1)/2 = n/2-1 by omega]
    omega
  have u : n-n/2 = n/2+1 := by omega
  rw [u, Nat.add_sub_cancel] at g
  rw [u,show (n-1)/2 = n/2 by omega]
  by_cases z : n/2 = 0
  · rw [z]; decide
  have p : n/2-1+1 = n/2 := by omega
  nlinarith [congrArg (fun a : ℕ => (n/2)*a) p]


lemma choose_sum (a b : ℕ) : (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ b,
      Nat.choose_one_right,Nat.choose_one_right,ih]
    ring

structure Balanced (l m a b : ℕ) : Prop where
  length : a+b = (l+m)/2
  left : a = l/2
  right : b = m/2 ∨ b = m-m/2
  pureL : a.choose 2 + (l-a).choose 2 = z l
  pureR : b.choose 2 + (m-b).choose 2 = z m
  mixed : a*b + (l-a)*(m-b) = l*m/2

lemma balanced_counts {l m a b : ℕ} (len : a+b = (l+m)/2) (left : a = l/2) :
    Balanced l m a b := by
  have right : b = m/2 ∨ b = m-m/2 := by omega
  have pureL : a.choose 2 + (l-a).choose 2 = z l := by rw [left,pair_total]
  have pureR : b.choose 2 + (m-b).choose 2 = z m := by
    rcases right with r|r
    · rw [r,pair_total]
    rw [r,show m-(m-m/2) = m/2 by omega,add_comm,pair_total]
  refine ⟨len,left,right,pureL,pureR,?_⟩
  have s := pair_total (l+m)
  rw [← len,show l+m-(a+b) = (l-a)+(m-b) by omega,choose_sum,choose_sum,z_sum] at s
  omega

abbrev Order (l m : ℕ) := (Fin l ⊕ Fin m) ≃ Fin (l+m)
variable {l m : ℕ}
def side (o : Order l m) (i : ℕ) (p : Fin l ⊕ Fin m) : Prop :=
  (o p).val ∈ Ico i (i+(l+m)/2)

instance (o : Order l m) (i : ℕ) (p : Fin l ⊕ Fin m) : Decidable (side o i p) := by
  unfold side
  infer_instance

def leftPorts (o : Order l m) (i : ℕ) := univ.filter fun p => side o i (.inl p)
def rightPorts (o : Order l m) (i : ℕ) := univ.filter fun p => side o i (.inr p)

theorem two_arcs (o : Order l m) :
    ∃ i, i+(l+m)/2 ≤ l+m ∧ Balanced l m (leftPorts o i).card (rightPorts o i).card := by
  let f := fun p : Fin l => (o (.inl p)).val
  let L := univ.image f
  have inj : Function.Injective f :=
    Fin.val_injective.comp (o.injective.comp Sum.inl_injective)
  have size : L.card = l := by simp [L,card_image_of_injective _ inj]
  have sub : L ⊆ range (l+m) := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (o (.inl p)).isLt
  obtain ⟨i,hi,w⟩ := bracket sub
  refine ⟨i,hi,balanced_counts ?_ ?_⟩
  · let U := univ.filter (side o i)
    have c : U.card = (leftPorts o i).card + (rightPorts o i).card := by
      simp only [U,leftPorts,rightPorts,card_filter,Fintype.sum_sum_type]
    rw [← c]
    let g := fun p => (o p).val
    have eq : U.image g = Ico i (i+(l+m)/2) := by
      ext j
      constructor
      · intro hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp hp).2
      intro hj
      have h : j < l+m := (mem_Ico.mp hj).2.trans_le hi
      refine mem_image.mpr ⟨o.symm ⟨j,h⟩,?_,?_⟩
      · simp [U,side,hj]
      simp [g]
    rw [← card_image_of_injective U (show Function.Injective g from Fin.val_injective.comp o.injective),eq,
      Nat.card_Ico]
    omega
  · have eq : (leftPorts o i).image f = L ∩ Ico i (i+(l+m)/2) := by
      ext j
      constructor
      · intro hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ p),(mem_filter.mp hp).2⟩
      intro hj
      obtain ⟨u,v⟩ := mem_inter.mp hj
      obtain ⟨p,_,rfl⟩ := mem_image.mp u
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p,v⟩)
    unfold window at w
    rw [size,← eq,card_image_of_injective _ inj] at w
    exact w

#print axioms two_arcs
end Harborth.Even47.Copy
