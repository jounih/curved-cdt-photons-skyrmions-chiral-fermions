import Init

namespace Astra988
open Lean.Grind Std

-- x denotes squared mass. The three moment orders are powers of x.
def str (f : Nat → Int) := f 1 + f 4 + f 4 - f 2 - f 2 - f 5
def valuation (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n % p = 0 then 1 + valuation p k (n/p) else 0
def vp (p n : Nat) := valuation p n n
def localStr (p : Nat) := str (fun x => (x:Int)^2 * (vp p x:Int))
def MomentLaw := str (fun x => (x:Int)^0) = 0 ∧ str (fun x => (x:Int)^1) = 0 ∧
  str (fun x => (x:Int)^2) = 0
theorem moments : MomentLaw := by unfold MomentLaw; decide
def PrimeLaw := localStr 2 = 56 ∧ localStr 5 = -25 ∧ (2:Nat)^56 ≠ 5^25
theorem primeWitness : PrimeLaw := by unfold PrimeLaw; decide
def OtherLaw := ∀ p, 2 ≤ p → p ≠ 2 → p ≠ 4 → p ≠ 5 → localStr p = 0
theorem otherPrimes : OtherLaw := by
  intro p hp h2 h4 h5
  by_cases h : p = 3
  · subst p; decide
  have h6 : 5 < p := by omega
  simp [localStr,str,vp,valuation,Nat.mod_eq_of_lt (show 1 < p by omega),
    Nat.mod_eq_of_lt (show 2 < p by omega), Nat.mod_eq_of_lt (show 4 < p by omega),
    Nat.mod_eq_of_lt h6]

-- A signed finite spectrum and a factored logarithm: each prime contributes
-- its signed weighted valuation times its formal logarithm.
def total (xs : List α) (f : α → Int) : Int := match xs with
  | [] => 0
  | x :: tail => f x + total tail f
private theorem addSum (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega
private theorem zeroSum (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]
private theorem swapSum (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [total,zeroSum]
  | cons i xs ih => simp only [total,ih,addSum]
private theorem scaleSum (xs : List α) (f : α → Int) (a : Int) :
    total xs (fun i => a*f i) = a*total xs f := by
  induction xs <;> simp_all [total,Int.mul_add]
def SplitLaw := ∀ (mass primes : List Nat) (weight logPrime : Nat → Int),
  total mass (fun x => weight x * total primes (fun p => (vp p x:Int)*logPrime p)) =
  total primes (fun p => logPrime p * total mass (fun x => weight x*(vp p x:Int)))
theorem valuationSplit : SplitLaw := by
  intro xs ps w l
  simp only [← scaleSum]
  rw [swapSum]
  congr 1
  funext j
  congr 1
  funext i
  grind only

def FlatLaw := ∀ (K : Type) [CommRing K] (u v w f g h : K), u*v = w →
  u*(v*h-g) - (w*h-f) + (u*g-f) = 0
theorem twistedTriangle : FlatLaw := by
  intro K _ u v w f g h hw
  subst w
  grind only

-- Finite vectors over an arbitrary linearly ordered commutative ring.
def pairing {R α : Type} [CommRing R] (xs : List α) (v w : α → R) : R :=
  match xs with
  | [] => 0
  | i :: tail => v i*w i + pairing tail v w
def dot {R : Type} [CommRing R] (n : Nat) := @pairing R (Fin n) _ (List.finRange n)
private theorem bilinear {R α : Type} [CommRing R] (xs : List α) (v w z : α → R) (a : R) :
    pairing xs v (fun i => w i+a*z i) = pairing xs v w+a*pairing xs v z := by
  induction xs with
  | nil => simp only [pairing]; grind only
  | cons i xs ih => simp only [pairing,ih]; grind only
private theorem dotSelf {R α : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (xs : List α) (v : α → R) : 0 ≤ pairing xs v v := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    have h := OrderedRing.sq_nonneg (a := v i)
    rw [Semiring.pow_two] at h
    simpa only [AddCommMonoid.zero_add,pairing] using OrderedAdd.add_le_add h ih

def GramLaw := ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (n m k : Nat) (v : Fin n → R)
  (A : (Fin n → R) → Fin m → R) (At : (Fin m → R) → Fin n → R)
  (B : (Fin k → R) → Fin n → R) (Bt : (Fin n → R) → Fin k → R)
  (W : (Fin m → R) → Fin m → R) (xi : R),
  (∀ x y, dot n x (At y) = dot m (A x) y) →
  (∀ x y, dot n x (B y) = dot k (Bt x) y) →
  (∀ y, 0 ≤ dot m y (W y)) → 0 ≤ xi →
  let Hv := fun i => At (W (A v)) i + xi * B (Bt v) i
  dot n v Hv = dot m (A v) (W (A v)) + xi*dot k (Bt v) (Bt v) ∧ 0 ≤ dot n v Hv
theorem ashtekarGram : GramLaw := by
  intro R _ _ _ _ _ _ n m k v A At B Bt W xi ha hb hw hx
  dsimp only
  have h : dot n v (fun i => At (W (A v)) i + xi * B (Bt v) i) =
      dot n v (At (W (A v))) + xi * dot n v (B (Bt v)) := bilinear _ _ _ _ _
  rw [h,ha,hb]
  constructor
  · rfl
  · simpa only [AddCommMonoid.zero_add,dot] using
      OrderedAdd.add_le_add (hw (A v)) (OrderedRing.mul_nonneg hx (dotSelf (List.finRange k) (Bt v)))

-- Integer Cartan weights: SU(4) has fourth entry -(a+b+c).
def doublet (n : Nat) (a b c t : Int) :=
  (a+t)^n + (a-t)^n + (b+t)^n + (b-t)^n + (c+t)^n + (c-t)^n +
  (-(a+b+c)+t)^n + (-(a+b+c)-t)^n
def AnomalyLaw := ∀ a b c l r : Int,
  doublet 1 a b c l + doublet 1 (-a) (-b) (-c) r = 0 ∧
  doublet 3 a b c l + doublet 3 (-a) (-b) (-c) r = 0
theorem generationTrace : AnomalyLaw := by
  intro a b c l r
  unfold doublet
  constructor <;> grind only
def EightLaw := doublet 3 1 1 1 0 = -48
theorem incompleteTrace : EightLaw := by unfold EightLaw; decide
end Astra988
