import Init

namespace Astra1011

def squares (xs : List Nat) := (xs.map (fun a => a*a)).sum

private theorem twice_product (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    grind
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    grind

private theorem cross (a : Nat) (xs : List Nat) :
    2*a*xs.sum ≤ xs.length*(a*a) + squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons b bs ih =>
    have h := twice_product a b
    simp [squares, List.sum_cons] at *
    grind

def IPRLaw := ∀ xs : List Nat,
  xs.sum*xs.sum ≤ xs.length*squares xs ∧ squares xs ≤ xs.sum*xs.sum

theorem bounds : IPRLaw := by
  intro xs
  induction xs with
  | nil => simp [squares]
  | cons a xs ih =>
    have h := cross a xs
    simp [squares, List.sum_cons] at *
    grind

def EndpointLaw := ∀ n a : Nat,
  (List.replicate n a).sum = n*a ∧ squares (List.replicate n a) = n*(a*a) ∧
  (a :: List.replicate n 0).sum = a ∧ squares (a :: List.replicate n 0) = a*a

theorem endpoints : EndpointLaw := by
  intro n a
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    simp [List.replicate_succ, squares, List.sum_cons] at *
    grind

def SharpLaw := ∀ n a : Nat,
  n*squares (List.replicate n a) = (List.replicate n a).sum^2 ∧
  squares (a :: List.replicate n 0) = (a :: List.replicate n 0).sum^2

theorem sharp : SharpLaw := by
  intro n a
  obtain ⟨h₁, h₂, h₃, h₄⟩ := endpoints n a
  rw [h₁, h₂, h₃, h₄]
  grind

def NormalizationLaw := (1+1+1 : Nat) = 3 ∧ (3 : Nat)/3 = 1
theorem normalization : NormalizationLaw := by unfold NormalizationLaw; decide

def HalvingLaw := (2 : Nat)^2 = 4 ∧ (2 : Nat)^4 = 16 ∧ (16 : Nat)/4 = 4
theorem halving : HalvingLaw := by unfold HalvingLaw; decide

end Astra1011
