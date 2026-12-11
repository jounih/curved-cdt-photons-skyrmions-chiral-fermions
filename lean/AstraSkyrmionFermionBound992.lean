import Init

namespace Astra992
open Lean.Grind Std

-- Real coordinates of (z₁,z₂) in a chirality eigenspace.
structure Four (R : Type) where
  a : R
  b : R
  c : R
  d : R

def bar {R} [CommRing R] (q : Four R) : Four R := ⟨q.a,-q.b,-q.c,-q.d⟩
def mass {R} [CommRing R] (q x : Four R) : Four R :=
  ⟨q.a*x.a-q.d*x.b+q.c*x.c-q.b*x.d,
   q.d*x.a+q.a*x.b+q.b*x.c+q.c*x.d,
   -q.c*x.a-q.b*x.b+q.a*x.c+q.d*x.d,
   q.b*x.a-q.c*x.b-q.d*x.c+q.a*x.d⟩
def scale {R} [CommRing R] (s : R) (v : Four R) : Four R :=
  ⟨s*v.a,s*v.b,s*v.c,s*v.d⟩

def dot {R} [CommRing R] (x y : Four R) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def AdjointLaw := ∀ (R : Type) [CommRing R] (q x y : Four R),
  dot (mass q x) y = dot x (mass (bar q) y)
theorem massAdjoint : AdjointLaw := by
  intro R _ q x y
  unfold dot mass bar
  grind only

def Unitarity := ∀ (R : Type) [CommRing R] (q x : Four R),
  mass (bar q) (mass q x) = scale (q.a*q.a+q.b*q.b+q.c*q.c+q.d*q.d) x
theorem massUnitarity : Unitarity := by
  intro R _ q x
  simp only [mass,bar,scale,Four.mk.injEq]
  grind only

-- In the flip eigenbasis, the even terms are off diagonal and the pion
-- contribution is diagonal. D and F can act on the entire spatial graph.
abbrev Space (R S : Type) := S → R
def neg {R S} [CommRing R] (v : Space R S) : Space R S := fun i => -v i
def FlipLaw := ∀ (R S : Type) [CommRing R] (D F P : Space R S → Space R S),
  (∀ z, D (neg z) = neg (D z)) → (∀ z, P (neg z) = neg (P z)) →
  ∀ x y i, (P x i + D (neg y) i, -(F x i - P (neg y) i)) =
    (-(-P x i + D y i), -(F x i + P y i))
theorem conjugateHamiltonian : FlipLaw := by
  intro R S _ D F P hd hp x y i
  rw [hd,hp]
  simp only [Prod.mk.injEq,neg]
  grind only

def EigenpairLaw := ∀ (R S : Type) [CommRing R] (D F P : Space R S → Space R S),
  (∀ z, D (neg z) = neg (D z)) → (∀ z, P (neg z) = neg (P z)) →
  ∀ x y e, (∀ i, P x i + D y i = e * x i) → (∀ i, F x i - P y i = e * y i) →
  ∀ i, (-P x i + D (neg y) i, F x i + P (neg y) i) = ((-e)*x i, (-e)*(-y i))
theorem conjugateEigenpair : EigenpairLaw := by
  intro R S _ D F P hd hp x y e hx hy i
  rw [hd,hp]
  have h₁ := hx i
  have h₂ := hy i
  simp only [Prod.mk.injEq,neg]
  grind only

-- Spin and isospin have independent antisymmetric sewing tensors.
def sew {R} [CommRing R] (conj : R → R) (v : Bool → Bool → R) (s f : Bool) : R :=
  if s == f then conj (v (!s) (!f)) else -conj (v (!s) (!f))
def RealityLaw := ∀ (R : Type) [CommRing R] (conj : R → R),
  (∀ x, conj (conj x) = x) → (∀ x, conj (-x) = -conj x) →
  ∀ v s f, sew conj (sew conj v) s f = v s f
theorem doubletSquare : RealityLaw := by
  intro R _ conj hc hn v s f
  cases s <;> cases f <;> simp [sew,hc,hn,AddCommGroup.neg_neg]

-- Signed count for paths with invertible endpoints, after identifying
-- the negative count for the conjugate field with the positive count.
theorem reversedFlow (n a b : Int) : (n-a)-(n-b) = 0-(a-b) := by omega

-- Squared-energy expectation for a normalized eigenstate at U=I:
-- z = ||H(0)x||² and w = <x,Wx>, with W a positive connection Laplacian.
def GapLaw := ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (m z w e : R), 0 ≤ m → 0 ≤ z → 0 ≤ w →
  e*e = z + (2*m)*w + m*m → m*m ≤ e*e
theorem identityVacuumGap : GapLaw := by
  intro R _ _ _ _ _ _ m z w e hm hz hw he
  have hp : 0 ≤ (2*m)*w := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hm) hw
  grind

end Astra992
