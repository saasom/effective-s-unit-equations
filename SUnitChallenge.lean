module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin

/-!
# Effective rational S-unit equations

The support condition is imposed on reduced fractions of either sign.
All logarithms are natural. The auxiliary scales spell out the Granville
multiplier at degree d and reciprocal precision m.
-/

@[expose] public section
noncomputable section
namespace EffectiveSUnit
open Real

/-- A nonzero rational whose reduced numerator and denominator have all prime factors in S. -/
def IsSUnit (S : Finset ℕ) (u : ℚ) : Prop :=
  u ≠ 0 ∧ (∀ p ∈ u.num.natAbs.primeFactors, p ∈ S) ∧ (∀ p ∈ u.den.primeFactors, p ∈ S)

/-- Logarithmic Weil height on ℚ, using the absolute numerator and positive denominator. -/
def ratHeight (u : ℚ) : ℝ := log (max |(u.num : ℝ)| (u.den : ℝ))

/-- Sum of the natural logs of the primes in S, each counted once. -/
def logSum (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p

namespace Bounds

/-- Reciprocal precision m scaled by 10⁴. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times d times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Double base-two exponential of the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple natural exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- Granville's explicit height multiplier, the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

/-- Simultaneous height inequality for rational S-units summing to one.
The coefficient of the maximum is positive for ε < 1 and vanishes at ε = 1. -/
public theorem effective_s_unit_equation (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (u v : ℚ)
    (hu : IsSUnit S u) (hv : IsSUnit S v) (he : u + v = 1) :
    (1 - ε) * max (ratHeight u) (ratHeight v) <
      logSum S + 3 * (1 + log 2) * granvilleCutoff 3 ⌈1 / ε⌉₊ := by sorry

end EffectiveSUnit
