import UpperEdges
import KTwoSupport

namespace Harborth.Two.GridModel
open Harborth.Upper
variable {K : Type} [Field K] {m n : ℕ}

def labels (x : Row m → K) (w : Row n → K) (hx : Function.Injective x)
    (hw : Function.Injective w) : Labels K m n where
  x := x
  w := w
  hx := hx
  hw := hw
  a := 0
  b := 1
  s := 0
  t := 1
  ab := by exact Fin.zero_ne_one
  st := by exact Fin.zero_ne_one

def special (i : Fin 2) : Row m := Fin.castLE (by omega) i
def ordinary (i : Fin m) : Row m := i.succ.succ

def source (r : Row m) : V 2 m n :=
  Fin.cases (.inl 0) (Fin.cases (.inl 1) (fun i => .inr (.inl i))) r

def target (j : Row n) : V 2 m n :=
  Fin.cases (.inl 0) (Fin.cases (.inl 1) (fun i => .inr (.inr i))) j

def src (e : Cell m n) : V 2 m n := source e.1
def dst (e : Cell m n) : V 2 m n := target e.2

@[simp] theorem source_special (i : Fin 2) :
    source (m := m) (n := n) (special i) = .inl i := by
  fin_cases i <;> rfl

@[simp] theorem target_special (i : Fin 2) :
    target (m := m) (n := n) (special i) = .inl i := by
  fin_cases i <;> rfl

@[simp] theorem source_ordinary (i : Fin m) :
    source (n := n) (ordinary i) = .inr (.inl i) := by simp [ordinary, source]

@[simp] theorem target_ordinary (j : Fin n) :
    target (m := m) (ordinary j) = .inr (.inr j) := by simp [ordinary, target]

end Harborth.Two.GridModel
