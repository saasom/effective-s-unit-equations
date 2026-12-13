module

public import EffectiveGranville.Charts
public import EffectiveGranville.Main
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The three factors of the rational S-unit equation

Apply the additive whole-value estimate to each summand separately.
This keeps the same constant even if one numerator is negative.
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

open Polynomial
open EffectiveGranville (homEval height coeffNorm rad H)

private noncomputable abbrev f : ℤ[X] := X ^ 2 - X

private theorem primitive : f.IsPrimitive :=
  (monic_X_pow_sub (by rw [degree_X]; norm_num : (X : ℤ[X]).degree < ↑(2 : ℕ))).isPrimitive

private theorem separable : (f.map (Int.castRingHom ℚ)).Separable := by
  rw [f, Polynomial.map_sub, Polynomial.map_pow, map_X,
    show (X : ℚ[X]) ^ 2 - X = X * (X - C 1) by simp; ring]
  exact separable_X.mul separable_X_sub_C ⟨1, -1, by simp⟩

private theorem degree_two : f.natDegree = 2 := by
  simp [f, natDegree_sub_eq_left_of_natDegree_lt
    (show (X : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree by simp)]

private theorem support_f : f.support = {1, 2} := by
  ext i
  simp only [f, mem_support_iff, coeff_sub, coeff_X_pow, coeff_X, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> simp_all
  omega

private theorem height_f : height f = 1 + log 2 := by
  rw [height, coeffNorm, support_f]
  norm_num [f, coeff_X_pow, coeff_X]

private theorem cubic (x y : ℤ) : homEval f 3 x y = x * y * (x - y) := by
  rw [homEval, support_f]
  norm_num [f, coeff_X_pow, coeff_X]
  ring

/-- Subtracting from one preserves the reduced denominator. Cancelling it gives
the signed numerator, including when u lies outside the unit interval. -/
private theorem complement {u v : ℚ} (he : u + v = 1) :
    v.den = u.den ∧ v.num = ↑u.den - u.num := by
  rw [show v = 1 - u from eq_sub_iff_add_eq.mpr ((add_comm v u).trans he)]
  refine ⟨Rat.ofNat_sub_den 1 u, ?_⟩
  apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr u.den_ne_zero)
  simpa using Rat.sub_num_den' 1 u

private theorem log_rad_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hs : n.primeFactors ⊆ S) : log (rad n) ≤ logSum S := by
  rw [rad, Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
    log_nonneg (by exact_mod_cast (hS p hp).one_lt.le)

private theorem one_height (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (u v : ℚ)
    (hu : IsSUnit S u) (hv : IsSUnit S v) (he : u + v = 1) :
    (1 - ε) * ratHeight u <
      logSum S + 3 * (1 + log 2) * granvilleCutoff 3 ⌈1 / ε⌉₊ := by
  have hx := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu.1)
  have hy := u.den_ne_zero
  have hz := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hv.1)
  have value : (homEval f 3 u.num u.den).natAbs = u.num.natAbs * u.den * v.num.natAbs := by
    rw [cubic, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, (complement he).2,
      ← neg_sub u.num (↑u.den : ℤ), Int.natAbs_neg]
  have nonzero : homEval f 3 u.num u.den ≠ 0 :=
    Int.natAbs_ne_zero.mp (value.trans_ne (mul_ne_zero (mul_ne_zero hx hy) hz))
  have support : (homEval f 3 u.num u.den).natAbs.primeFactors ⊆ S := by
    rw [value, Nat.primeFactors_mul (mul_ne_zero hx hy) hz, Nat.primeFactors_mul hx hy]
    exact Finset.union_subset (Finset.union_subset (fun _ => hu.2.1 _) (fun _ => hu.2.2 _))
      (fun _ => hv.2.1 _)
  have bound := EffectiveGranville.Descent.granville_additive EffectiveGranville.Descent.strong
    f 3 primitive separable (by rw [degree_two]; decide) (by rw [degree_two]) (by decide)
    ε hε hε' u.num u.den u.isCoprime_num_den nonzero
  have coord : H u.num u.den = ratHeight u := by simp [H, ratHeight]
  rw [coord, height_f, Nat.cast_ofNat, show (3 : ℝ) - 2 = 1 by norm_num,
    show EffectiveGranville.granvilleCutoff = granvilleCutoff from rfl] at bound
  exact bound.trans_le (add_le_add_left (log_rad_le hS support) _)

/-- Simultaneous height inequality for rational S-units summing to one.
The coefficient of the maximum is positive for ε < 1 and vanishes at ε = 1. -/
public theorem effective_s_unit_equation (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (u v : ℚ)
    (hu : IsSUnit S u) (hv : IsSUnit S v) (he : u + v = 1) :
    (1 - ε) * max (ratHeight u) (ratHeight v) <
      logSum S + 3 * (1 + log 2) * granvilleCutoff 3 ⌈1 / ε⌉₊ := by
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hε')]
  exact max_lt (one_height S hS ε hε hε' u v hu hv he)
    (one_height S hS ε hε hε' v u hv hu ((add_comm v u).trans he))

end EffectiveSUnit
