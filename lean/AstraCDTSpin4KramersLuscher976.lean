import Init

namespace Astra976
open Lean.Grind Std

-- Entries of the Clifford representation over the Gaussian integers.
abbrev GI := Int × Int
abbrev Mat := Fin 4 → Fin 4 → GI
def add (x y : GI) : GI := (x.1+y.1,x.2+y.2)
def mul (x y : GI) : GI := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def cj (x : GI) : GI := (x.1,-x.2)
def mm (a b : Mat) (i j : Fin 4) : GI :=
  add (add (mul (a i 0) (b 0 j)) (mul (a i 1) (b 1 j)))
      (add (mul (a i 2) (b 2 j)) (mul (a i 3) (b 3 j)))
def charge (i j : Fin 4) : GI :=
  if i.val / 2 = j.val / 2 && i != j then
    (if i.val % 2 = 0 then 1 else -1,0) else (0,0)
def gamma (k i j : Fin 4) : GI := Id.run do
  if i.val / 2 = j.val / 2 then return (0,0)
  let u := i.val % 2
  let v := j.val % 2
  let s : Int := if i.val < 2 then -1 else 1
  match k.val with
  | 0 => return if u != v then (0,s) else (0,0)
  | 1 => return if u != v then (if u = 0 then s else -s,0) else (0,0)
  | 2 => return if u = v then (0,if u = 0 then s else -s) else (0,0)
  | _ => return if u = v then (1,0) else (0,0)
def chir (i j : Fin 4) : GI :=
  if i = j then (if i.val < 2 then 1 else -1,0) else (0,0)

def CliffordLaw := ∀ k i j : Fin 4,
  mm charge (fun a b => cj (gamma k a b)) i j = mm (gamma k) charge i j
theorem cliffordReality : CliffordLaw := by unfold CliffordLaw; decide
def ChirLaw := ∀ i j : Fin 4, mm charge chir i j = mm chir charge i j
theorem chiralityReality : ChirLaw := by unfold ChirLaw; decide
def SquareLaw := ∀ i j : Fin 4, mm charge charge i j = (if i=j then (-1,0) else (0,0))
theorem kramersSquare : SquareLaw := by unfold SquareLaw; decide

-- Commuting scalars with complex conjugation. Specialize the scalar ring to
-- the complex numbers and bar to conjugation. a,b,c,d are row-major.
def SUlaw := ∀ (K : Type) [CommRing K] (bar : K → K) (a b c d : K),
  bar a*a+bar c*c=1 → bar a*b+bar c*d=0 →
  bar b*a+bar d*c=0 → bar b*b+bar d*d=1 → a*d-b*c=1 →
  bar c = -b ∧ bar d = a ∧ bar a = d ∧ bar b = -c
theorem suIntertwiner : SUlaw := by
  intro K _ bar a b c d h₁ h₂ h₃ h₄ hd
  have hA : bar a*(a*d-b*c) = (bar a*a+bar c*c)*d-(bar a*b+bar c*d)*c := by grind only
  have hC : bar c*(a*d-b*c) = (bar a*b+bar c*d)*a-(bar a*a+bar c*c)*b := by grind only
  have hB : bar b*(a*d-b*c) = (bar b*a+bar d*c)*d-(bar b*b+bar d*d)*c := by grind only
  have hD : bar d*(a*d-b*c) = (bar b*b+bar d*d)*a-(bar b*a+bar d*c)*b := by grind only
  grind only

def DetLaw := ∀ (K : Type) [CommRing K] (bar : K → K) (a b c d : K),
  bar a*a+bar c*c=1 → bar a=d → bar c = -b → a*d-b*c=1
theorem symplecticTwo : DetLaw := by
  intro K _ bar a b c d h h₁ h₂
  grind only

-- Columns of a four by four matrix. Pull back J with pairings 12 and 34.
abbrev Col (R : Type) := R × R × R × R
def bracket {R : Type} [CommRing R] (a b : Col R) :=
  a.1*b.2.1-a.2.1*b.1+a.2.2.1*b.2.2.2-a.2.2.2*b.2.2.1
def minor3 {R : Type} [CommRing R] (a b c d e f g h i : R) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 {R : Type} [CommRing R] (a b c d : Col R) :=
  a.1 * minor3 b.2.1 c.2.1 d.2.1 b.2.2.1 c.2.2.1 d.2.2.1 b.2.2.2 c.2.2.2 d.2.2.2 -
  b.1 * minor3 a.2.1 c.2.1 d.2.1 a.2.2.1 c.2.2.1 d.2.2.1 a.2.2.2 c.2.2.2 d.2.2.2 +
  c.1 * minor3 a.2.1 b.2.1 d.2.1 a.2.2.1 b.2.2.1 d.2.2.1 a.2.2.2 b.2.2.2 d.2.2.2 -
  d.1 * minor3 a.2.1 b.2.1 c.2.1 a.2.2.1 b.2.2.1 c.2.2.1 a.2.2.2 b.2.2.2 c.2.2.2
def PfLaw := ∀ (R : Type) [CommRing R] (a b c d : Col R),
  det4 a b c d = bracket a b*bracket c d-bracket a c*bracket b d+bracket a d*bracket b c
theorem pfaffianPullback : PfLaw := by
  intro R _ a b c d
  unfold det4 minor3 bracket
  grind only
def FourLaw := ∀ (R : Type) [CommRing R] (a b c d : Col R),
  bracket a b=1 → bracket c d=1 → bracket a c=0 → bracket a d=0 → det4 a b c d=1
theorem symplecticFour : FourLaw := by
  intro R _ a b c d h₁ h₂ h₃ h₄
  rw [pfaffianPullback R a b c d,h₁,h₂,h₃,h₄]
  grind only

-- Work on the underlying real vector space. H and its sign enter through
-- the induced commutation with S. D below denotes a times the overlap.
def ProjectorLaw := ∀ (V : Type) (sub : V → V → V) (half G S T D : V → V),
  (∀ x y, T (sub x y) = sub (T x) (T y)) → (∀ x, T (half x) = half (T x)) →
  (∀ x, T (G x) = G (T x)) → (∀ x, T (S x) = S (T x)) →
  (∀ x, D x = sub x (sub (sub x x) (G (S x)))) →
  let hat := fun x => G (sub x (D x))
  (∀ x, T (hat x) = hat (T x)) ∧
  (∀ x, T (half (sub x (hat x))) = half (sub (T x) (hat (T x))))
theorem overlapReality : ProjectorLaw := by
  intro V sub half G S T D hsub hhalf hG hS hD
  dsimp
  constructor <;> intro x <;> simp only [hD,hhalf,hsub,hG,hS]

-- Explicit arithmetic readings for the controlled-English auditor.
def conjugateLeftReal (k i j : Fin 4) :=
  (mm charge (fun a b => cj (gamma k a b)) i j).1
def conjugateLeftImag (k i j : Fin 4) :=
  (mm charge (fun a b => cj (gamma k a b)) i j).2
def conjugateRightReal (k i j : Fin 4) := (mm (gamma k) charge i j).1
def conjugateRightImag (k i j : Fin 4) := (mm (gamma k) charge i j).2

theorem gammaEntries (k i j : Fin 4) :
    conjugateLeftReal k i j = conjugateRightReal k i j ∧
    conjugateLeftImag k i j = conjugateRightImag k i j :=
  ⟨congrArg Prod.fst (cliffordReality k i j), congrArg Prod.snd (cliffordReality k i j)⟩

-- Rational coordinates of the standard SU(2) chart, including its full
-- unit-column equation. The general ring result above needs no chart.
def quaternionDet (a b c d : Rat) : Rat :=
  (a*a+b*b) - (c*(-c)-d*d)
theorem unitQuaternionDet (a b c d : Rat) (h : a*a+b*b+c*c+d*d=1) :
    quaternionDet a b c d = 1 := by
  unfold quaternionDet
  grind only

end Astra976
