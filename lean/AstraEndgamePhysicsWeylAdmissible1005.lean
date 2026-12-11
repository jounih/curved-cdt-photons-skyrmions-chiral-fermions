import Init

namespace Astra1005
open Lean.Grind

-- A symmetric matrix has three diagonal and three independent off-diagonal entries.
structure Sym (R : Type) where
  x : R
  y : R
  z : R
  xy : R
  xz : R
  yz : R

variable {R : Type} [CommRing R]
def tr (m : Sym R) := m.x + m.y + m.z
def frob (m : Sym R) := m.x^2 + m.y^2 + m.z^2 + 2*(m.xy^2+m.xz^2+m.yz^2)
def iso (a : R) : Sym R := ⟨a,a,a,0,0,0⟩
def add (u v : Sym R) : Sym R :=
  ⟨u.x+v.x,u.y+v.y,u.z+v.z,u.xy+v.xy,u.xz+v.xz,u.yz+v.yz⟩
def triple (m : Sym R) : Sym R := ⟨3*m.x,3*m.y,3*m.z,3*m.xy,3*m.xz,3*m.yz⟩
def weyl3 (m : Sym R) : Sym R :=
  ⟨3*m.x-tr m,3*m.y-tr m,3*m.z-tr m,3*m.xy,3*m.xz,3*m.yz⟩
def SplitLaw := ∀ (R : Type) [CommRing R] (m : Sym R),
  add (weyl3 m) (iso (tr m)) = triple m ∧ tr (weyl3 m) = 0 ∧
  9*frob m = frob (weyl3 m) + 3*(tr m)^2
theorem decomposition : SplitLaw := by
  intro R _ m
  cases m
  simp only [add,weyl3,iso,triple,tr,frob,Sym.mk.injEq]
  grind only

def five (a b c d e : R) : Sym R := ⟨a,b,-(a+b),c,d,e⟩
def FiveLaw := ∀ (R : Type) [CommRing R] (m : Sym R),
  tr m = 0 ↔ m = five m.x m.y m.xy m.xz m.yz
theorem fiveCoordinates : FiveLaw := by
  intro R _ m
  cases m
  simp only [tr,five,Sym.mk.injEq]
  grind only

-- All fields left-handed, including the conjugates of the right-handed fields.
-- Charges are 6Y. Entries are Q, L, u-conjugate, d-conjugate, e-conjugate, nu-conjugate.
def leftSum (n : Nat) : Int := 6*(1:Int)^n + 2*(-3:Int)^n
def fullSum (n : Nat) : Int := leftSum n + 3*(-4:Int)^n + 3*(2:Int)^n + (6:Int)^n + (0:Int)^n
def TraceLaw := fullSum 1 = 0 ∧ fullSum 3 = 0 ∧ leftSum 3 = -48 ∧ leftSum 3 ≠ 0
theorem hypercharge : TraceLaw := by unfold TraceLaw; decide
end Astra1005
