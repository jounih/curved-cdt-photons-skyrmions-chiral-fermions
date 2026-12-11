import Init

namespace Astra986
open Lean.Grind Std

-- The two halves of the eight-component flavor pair. Each spin pair carries
-- C acting by (a,b) ↦ (b,-a). The remaining indices are spectators.
abbrev Field (K : Type) := Fin 2 → Fin 8 → Bool → Bool → K

def theta {K : Type} [CommRing K] (bar : K → K) (v : Field K) : Field K :=
  fun r j f s => if s then -bar (v r j (!f) false) else bar (v r j (!f) true)

def SquareLaw := ∀ (K : Type) [CommRing K] (bar : K → K),
  (∀ x, bar (bar x) = x) → (∀ x, bar (-x) = -bar x) →
  ∀ v : Field K, theta bar (theta bar v) = fun r j f s => -(v r j f s)

theorem kramersSquare : SquareLaw := by
  intro K _ bar inv neg v
  funext r j f s
  cases f <;> cases s <;> simp [theta,inv,neg]

def swap {V : Type} (v : V × V) := (v.2,v.1)
def diag {V : Type} (a b : V → V) (v : V × V) := (a v.1,b v.2)
def SwapLaw := ∀ (V : Type) (u ubar : V → V) (v : V × V),
  swap (diag ubar u (swap v)) = diag u ubar v

theorem swapConjugates : SwapLaw := by intro V u ubar v; rfl

-- Multiplication by the primitive fourth root i on Gaussian integers.
def rot (z : Int × Int) : Int × Int := (-z.2,z.1)
def root (k : Nat) : Int × Int := match k % 4 with
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)
def add (a b : Int × Int) := (a.1+b.1,a.2+b.2)
def RootLaw := ∀ k : Nat, root (k+1) = rot (root k)
theorem rootStep : RootLaw := by
  intro k
  simp only [root, Nat.add_mod k 1 4]
  have : k%4 < 4 := Nat.mod_lt k (by decide)
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

def BlochLaw := ∀ k : Nat, add (add (root 0) (root k))
  (add (root (2*k)) (root (3*k))) = if 4 ∣ k then (4,0) else (0,0)
theorem fourCharacters : BlochLaw := by
  intro k
  have : k%4 < 4 := Nat.mod_lt k (by decide)
  have cases4 : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  simp only [root, Nat.mul_mod 2 k 4, Nat.mul_mod 3 k 4, Nat.dvd_iff_mod_eq_zero]
  rcases cases4 with h|h|h|h <;> rw [h] <;> decide

def sum4 {K : Type} [CommRing K] (f : Fin 4 → K) := f 0+f 1+f 2+f 3
theorem exchange (K : Type) [CommRing K] (f : Fin 4 → Fin 4 → K) :
    sum4 (fun i => sum4 (f i)) = sum4 (fun j => sum4 (fun i => f i j)) := by
  unfold sum4
  grind only

abbrev Tensor (K : Type) := Fin 4 → Fin 4 → K
abbrev Curv (K : Type) := Fin 4 → Fin 4 → Fin 4 → Fin 4 → K
def ric {K : Type} [CommRing K] (r : Curv K) (j l : Fin 4) := sum4 (fun i => r i j i l)
def corr {K : Type} [CommRing K] (r : Curv K) (h : Tensor K) (i j : Fin 4) :=
  sum4 (fun k => ric r i k * h k j + h i k * ric r k j) -
  2 * sum4 (fun k => sum4 (fun l => r i k j l * h k l))
def TraceLaw := ∀ (K : Type) [CommRing K] (r : Curv K) (h : Tensor K),
  (∀ i j, ric r i j = ric r j i) → (∀ i j, h i j = h j i) →
  sum4 (fun i => corr r h i i) = 0

private theorem distribute (K : Type) [CommRing K] (f g : Fin 4 → K) (a b : K) :
    sum4 (fun i => a*f i+b*g i) = a*sum4 f+b*sum4 g := by
  unfold sum4
  grind only

theorem curvatureTrace : TraceLaw := by
  intro K _ r h rs hs
  let term := fun i k l => r i k i l * h k l
  have commute : sum4 (fun i => sum4 (fun k => sum4 (fun l => term i k l))) =
      sum4 (fun k => sum4 (fun l => ric r k l * h k l)) := by
    rw [exchange K (fun i k => sum4 (fun l => term i k l))]
    congr 1
    funext k
    rw [exchange K (fun i l => term i k l)]
    congr 1
    funext l
    unfold term ric sum4
    grind only
  have part (i k : Fin 4) : ric r i k * h k i + h i k * ric r k i =
      1 * (ric r i k * h i k) + 1 * (ric r i k * h i k) := by
    rw [hs k i, rs k i]
    grind only
  unfold corr
  simp only [part]
  simp only [distribute]
  change sum4 (fun i => (1*sum4 (fun k => ric r i k*h i k)+1*sum4 (fun k => ric r i k*h i k)) -
      2*sum4 (fun k => sum4 (fun l => term i k l))) = 0
  let a := fun i => sum4 (fun k => ric r i k*h i k)
  let b := fun i => sum4 (fun k => sum4 (fun l => term i k l))
  change sum4 (fun i => (1*a i+1*a i)-2*b i)=0
  have step (i : Fin 4) : (1*a i+1*a i)-2*b i = 2*a i+(-2)*b i := by grind only
  have eq : sum4 b = sum4 a := commute
  simp only [step]
  rw [distribute,eq]
  grind only

-- A transported frame in each conjugate sector has conjugate determinant.
-- The product with its conjugate is one for a unit-modulus loop determinant.
def LoopLaw := ∀ (K : Type) [CommRing K] (a b : K),
  a*a+b*b=1 → (a*a-b*(-b), a*(-b)+b*a) = (1,0)
theorem pairedLoop : LoopLaw := by
  intro K _ a b h
  apply Prod.ext <;> dsimp <;> grind only

def SectorLaw := ∀ (V : Type) (j a b : V → V),
  (∀ x, j (a x) = b (j x)) → (∀ x, j (b x) = a (j x)) →
  ∀ v : V × V, swap (diag j j (diag a b v)) = diag a b (swap (diag j j v))
theorem pairedIntertwiner : SectorLaw := by
  intro V j a b ha hb v
  exact Prod.ext (hb v.2) (ha v.1)

def PositiveLaw := ∀ (R : Type) [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (a b : R),
  (a ≠ 0 ∨ b ≠ 0) → 0 < a*a+b*b
theorem nonzeroPairedDeterminant : PositiveLaw := by
  intro R _ _ _ _ _ _ a b h
  have ha := OrderedRing.sq_nonneg (a := a)
  have hb := OrderedRing.sq_nonneg (a := b)
  rcases h with h|h <;> have hp := OrderedRing.sq_pos h <;> grind

end Astra986
