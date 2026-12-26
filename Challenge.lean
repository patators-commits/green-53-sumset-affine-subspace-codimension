module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

@[expose] public section

open Finset Function

open scoped Pointwise

noncomputable section

namespace Green53

abbrev F := ZMod 2

abbrev V (n : ℕ) := Fin n → F

variable {n k : ℕ}

def Found (s : Set (V n)) (c : ℕ) : Prop :=
  ∃ S : AffineSubspace F (V n),
    (S : Set (V n)) ⊆ s ∧
    n ≤ Module.finrank F S.direction + c

def Works (k c : ℕ) : Prop :=
  ∀ (n : ℕ) (A : Fin k → Set (V n)),
    (⋃ i, A i) = Set.univ →
    Pairwise (Disjoint on A) →
    ∃ i, Found (A i + A i) c

def dot (a : V n) : V n →ₗ[F] F where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def sg (t : F) : ℤ := if t = 0 then 1 else -1

def χ (a x : V n) : ℤ := sg (dot a x)

def coeff (s : Finset (V n)) (a : V n) : ℤ :=
  ∑ y ∈ s, χ a y

def corr (f : V n → ℤ) (x : V n) : ℤ :=
  ∑ a, f a * χ a x

def w (s : Finset (V n)) (a : V n) : ℤ :=
  (coeff s a) ^ 2

theorem bogolyubov_four (n k : ℕ) (A : Fin k → Set (V n))
    (h : (⋃ i, A i) = Set.univ) :
    ∃ i, Found ((A i + A i) + (A i + A i)) (k ^ 2) := by
  sorry

theorem green_53_small :
    ∀ k : ℕ, k ≤ 2 → Works k (k - 1) := by
  sorry

end Green53

open Green53
