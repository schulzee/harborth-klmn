import EvenScalarRank
namespace Harborth.EvenScalar
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {N M : ℕ}

def Deg (n : ℕ) (f : K → K) := ∃ p : K[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t
namespace Deg
variable {f g : K → K} {a b c : ℕ}

theorem add (hf : Deg a f) (hg : Deg a g) : Deg a (fun t => f t + g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,i⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun t => by rw [eval_add,h,i]⟩

theorem mul (hf : Deg a f) (hg : Deg b g) (le : a+b ≤ c) :
    Deg c (fun t => f t * g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,i⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans ((Nat.add_le_add hp hq).trans le),fun t => by rw [eval_mul,h,i]⟩

theorem mono (hf : Deg a f) (le : a ≤ b) : Deg b f := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p,hp.trans le,h⟩

theorem konst (x : K) : Deg a (fun _ => x) := ⟨C x,by simp,fun _ => eval_C⟩
theorem var : Deg 1 (fun x : K => x) := ⟨X,by simp,fun _ => eval_X⟩
theorem power (n : ℕ) : Deg n (fun x : K => x ^ n) := ⟨X^n,by simp,fun _ => by simp⟩

theorem sum {x : Fin N → K} (hx : Function.Injective x) (hn : 2 ≤ N)
    (hf : Deg (N-2) f) : (∑ i, lagrangeWeight x i * f (x i)) = 0 := by
  obtain ⟨p,hp,h⟩ := hf
  simpa only [h] using sum_lagrange_eq_zero hx hn hp
end Deg

abbrev Tri (K : Type) := K → K → K → K

structure Box (a b c : ℕ) (P : Tri K) : Prop where
  first : ∀ v y, Deg a (fun x => P x v y)
  middle : ∀ x y, Deg b (fun v => P x v y)
  last : ∀ x v, Deg c (fun y => P x v y)

namespace Box
variable {a b c d e f g h i : ℕ} {P Q : Tri K}

theorem mul (p : Box a b c P) (q : Box d e f Q) (u : a+d ≤ g) (v : b+e ≤ h)
    (w : c+f ≤ i) : Box g h i (fun x t y => P x t y * Q x t y) :=
  ⟨fun _ _ => (p.first _ _).mul (q.first _ _) u,
    fun _ _ => (p.middle _ _).mul (q.middle _ _) v,
    fun _ _ => (p.last _ _).mul (q.last _ _) w⟩

theorem add (p : Box a b c P) (q : Box a b c Q) :
    Box a b c (fun x t y => P x t y + Q x t y) :=
  ⟨fun _ _ => (p.first _ _).add (q.first _ _),
    fun _ _ => (p.middle _ _).add (q.middle _ _),
    fun _ _ => (p.last _ _).add (q.last _ _)⟩

theorem powers (k m l : ℕ) : Box k m l (fun x v y : K => x^k * v^m * y^l) :=
  ⟨fun _ _ => ((Deg.power _).mul (Deg.konst (a:=0) _) (le_refl _)).mul
      (Deg.konst (a:=0) _) (by omega),
   fun _ _ => ((Deg.konst (a:=0) _).mul (Deg.power _) (le_refl _)).mul
      (Deg.konst (a:=0) _) (by omega),
   fun _ _ => (Deg.konst (a:=0) _).mul (Deg.power _) (by omega)⟩

theorem w : Box 1 0 1 (fun x _ y : K => x + y) :=
  ⟨fun _ _ => Deg.var.add (Deg.konst _), fun _ _ => Deg.konst _,
    fun _ _ => (Deg.konst _).add Deg.var⟩

theorem Y : Box 0 0 1 (fun _ _ y : K => y) :=
  ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.var⟩

theorem konst (x : K) : Box 0 0 0 (fun _ _ _ => x) :=
  ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
end Box
end
end Harborth.EvenScalar
