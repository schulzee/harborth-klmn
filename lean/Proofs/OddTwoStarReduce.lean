import OddTwoStarGauge
import EvenStageDual
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.EvenScalar Harborth.EvenScalar.Grid Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
    (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))

lemma U_general {S : Finset (Fin (2*d))} {b : ℕ} (g : D.FreeGauge S) (hc : c ∈ S)
    (ha : 3 ≤ a) (P : K → K → K → K) (h1 : ∀ v y, Deg b (fun s => P s v y))
    (h3 : ∀ s v, Deg (a-3) (P s v)) (k t l : ℕ) (hk : k+b+2 ≤ 2*a) (hl : l ≤ a+1) :
    U D c P k t l = ∑ j ∈ S, lagrangeWeight D.u j * D.u j ^ t *
      localTest D.x (fun p q => D.matrix p c q c) (fun s y => P s (D.u j) y) k l := by
  refine Eq.trans ?_ (reduce_test D.hx (by omega) D.u (fun s y v => P s v y)
    h1 (fun v s => h3 s v) (by omega) (by omega) (fun p q j => D.matrix p c q j)
    (fun p q => D.matrix p c q c) S (fun j => by simpa [hc] using g c j) t)
  unfold U Hsum
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    unfold tested; ring

lemma V_general {S : Finset (Fin (2*a+1))} {b : ℕ} (g : D.transpose.FreeGauge S) (hr : r ∈ S)
    (hd : 4 ≤ d) (P : K → K → K → K) (h1 : ∀ v y, Deg b (fun u => P u v y))
    (h2 : ∀ u y, Deg (d-4) (fun v => P u v y)) (p t l : ℕ) (hp : p+b+3 ≤ 2*d) (ht : t < d+2) :
    V D r c P p t l = ∑ q ∈ S, lagrangeWeight D.x q * D.x q ^ l *
      localTest D.u (fun i j => D.matrix r i r j) (fun u v => P u v (D.x q)) p t := by
  have gauge (q) : ∃ σ θ : Fin (2*d) → K, ∀ i j, i ≠ j →
      D.matrix r i q j - D.matrix r c q j =
        (if q ∈ S then D.matrix r i r j else 0) + σ i + θ j := by
    obtain ⟨σ,θ,h⟩ := g r q
    refine ⟨σ,fun j => θ j - D.matrix r c q j,fun i j ne => ?_⟩
    rw [← add_sub_assoc]
    have e := h i j ne
    simp only [hr,true_iff] at e
    exact congrArg (fun z => z - D.matrix r c q j) e
  refine Eq.trans ?_ (reduce_test D.hu (by omega) D.x P
    (fun y v => h1 v y) (fun y u => h2 u y) (by omega) (by omega)
    (fun i j q => D.matrix r i q j - D.matrix r c q j)
    (fun i j => D.matrix r i r j) S gauge l)
  unfold V Vsum
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    unfold tested; ring

lemma U_reduce {S : Finset (Fin (2*d))} (g : D.FreeGauge S) (hc : c ∈ S)
    (ha : 3 ≤ a) (P : K → K → K → K) (h1 : ∀ v y, Deg (a+1) (fun s => P s v y))
    (h3 : ∀ s v, Deg (a-3) (P s v)) (k t l : ℕ) (hk : k+3 ≤ a) (hl : l ≤ a+1) :
    U D c P k t l = ∑ j ∈ S, lagrangeWeight D.u j * D.u j ^ t *
      localTest D.x (fun p q => D.matrix p c q c) (fun s y => P s (D.u j) y) k l :=
  U_general D c g hc ha P h1 h3 k t l (by omega) hl

lemma V_reduce {S : Finset (Fin (2*a+1))} (g : D.transpose.FreeGauge S) (hr : r ∈ S)
    (hd : 4 ≤ d) (P : K → K → K → K) (h1 : ∀ v y, Deg (d+1) (fun u => P u v y))
    (h2 : ∀ u y, Deg (d-4) (fun v => P u v y)) (p t l : ℕ) (hp : p+4 ≤ d) (ht : t < d+2) :
    V D r c P p t l = ∑ q ∈ S, lagrangeWeight D.x q * D.x q ^ l *
      localTest D.u (fun i j => D.matrix r i r j) (fun u v => P u v (D.x q)) p t :=
  V_general D r c g hr hd P h1 h2 p t l (by omega) ht
end
end Harborth.EvenStage.OddTwo.Star
