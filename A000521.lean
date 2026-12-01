import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas



namespace JTruncations
open Polynomial

noncomputable def trunc (a : ℕ → ℚ) (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (a i)

theorem trunc_succ (a : ℕ → ℚ) (n : ℕ) :
    trunc a (n+1) = trunc a n + monomial (n+1) (a (n+1)) := by
  simp only [trunc, Finset.sum_range_succ (n := n+1)]

theorem coeff_trunc (a : ℕ → ℚ) (n m : ℕ) :
    (trunc a n).coeff m = if m ≤ n then a m else 0 := by
  classical
  by_cases hm : m ≤ n
  · rw [if_pos hm]
    unfold trunc
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro b _ h
      simp [coeff_monomial, h]
    · intro hh
      exact False.elim (hh (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hm]
    unfold trunc
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro b hb
    have := Finset.mem_range.mp hb
    have hne : b ≠ m := by omega
    simp [coeff_monomial, hne]

theorem coeff_shift (p : ℚ[X]) (k m : ℕ) (r : ℚ) :
    (monomial k r * p).coeff m = if k ≤ m then r * p.coeff (m-k) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

theorem trunc_logConcave (a : ℕ → ℚ) (hp : ∀ i, 0 < a i)
    (hl : ∀ i, a i * a (i+2) ≤ a (i+1) ^ 2) (n m : ℕ) :
    0 ≤ ((trunc a (n+1))^2 - trunc a n * trunc a (n+2)).coeff m := by
  have hr : Antitone (fun i => a (i+1) / a i) := by
    apply antitone_nat_of_succ_le
    intro i
    apply (div_le_div_iff₀ (hp (i+1)) (hp i)).2
    simpa [pow_two, mul_comm, Nat.add_assoc] using hl i
  have he : (trunc a (n+1))^2 - trunc a n * trunc a (n+2) =
      monomial (n+1) (a (n+1)) * trunc a (n+1) -
      monomial (n+2) (a (n+2)) * trunc a n := by
    rw [trunc_succ a (n+1), trunc_succ a n]
    ring
  rw [he, coeff_sub, coeff_shift, coeff_shift, coeff_trunc, coeff_trunc]
  by_cases h₁ : n+1 ≤ m
  · rw [if_pos h₁]
    by_cases h₂ : n+2 ≤ m
    · rw [if_pos h₂]
      by_cases h₃ : m-(n+2) ≤ n
      · have h₄ : m-(n+1) ≤ n+1 := by omega
        rw [if_pos h₃, if_pos h₄]
        apply sub_nonneg.mpr
        have hratio := hr (show m-(n+2) ≤ n+1 by omega)
        have hx := (div_le_div_iff₀ (hp (n+1)) (hp (m-(n+2)))).mp hratio
        have hi : m-(n+2)+1 = m-(n+1) := by omega
        rw [hi, mul_comm (a (m-(n+1)))] at hx
        exact hx
      · have h₄ : ¬ m-(n+1) ≤ n+1 := by omega
        rw [if_neg h₃, if_neg h₄]
        simp
    · have h₃ : m-(n+1) = 0 := by omega
      rw [if_neg h₂, h₃, if_pos (Nat.zero_le _), sub_zero]
      exact mul_nonneg (hp _).le (hp _).le
  · have h₂ : ¬ n+2 ≤ m := by omega
    rw [if_neg h₁, if_neg h₂, sub_zero]

def withPole (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => a i

theorem trunc_withPole_logConcave (a : ℕ → ℚ) (hp : ∀ i, 0 < a i)
    (hl : ∀ i, a i * a (i+2) ≤ a (i+1) ^ 2)
    (h0 : a 0 = 744) (h1 : a 1 = 196884) (n m : ℕ) :
    0 ≤ ((trunc (withPole a) (n+2))^2 -
      trunc (withPole a) (n+1) * trunc (withPole a) (n+3)).coeff m := by
  apply trunc_logConcave (withPole a) _ _ (n+1) m
  · intro i
    cases i with
    | zero => norm_num [withPole]
    | succ i => exact hp i
  · intro i
    cases i with
    | zero => norm_num [withPole, h0, h1]
    | succ i => exact hl i

#print axioms trunc_logConcave
#print axioms trunc_withPole_logConcave
end JTruncations

/-!
# OEIS A000521: coefficients of the modular invariant j

Source: https://oeis.org/A000521
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` (`n ≥ -1`) is the coefficient of `q^n` in `j(τ) = 1/q + 744 + 196884 q + ⋯`,
`q = e^(2πiτ)`. Conjecture (OEIS entry): `a(n)` for `n ≥ 0` is never a perfect power, and
`(a(n+1)/a(n))_{n ≥ 0}` is strictly decreasing.

Conventions:
* `j = E₄³ / Δ` with `E₄ = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ` and `Δ = q ∏_{k ≥ 1} (1 - q^k)^24`. So
  `q j = E₄³ · D⁻¹` in `ℤ⟦q⟧` with `D = ∏_{k ≥ 1} (1 - q^k)^24`, which has constant term `1`;
  the coefficient of `qⁿ` in `D` only involves the factors with `k ≤ n`. Then `a(n)` is the
  coefficient of `q^(n+1)` in `q j`; below `a n` is indexed by `n : ℕ` meaning `n ≥ 0`.
* A perfect power is `m ^ k` with `m : ℤ` and `k ≥ 2`.
-/

namespace OMA.S_oeis_a000521

open PowerSeries

/-- `D = ∏_{k ≥ 1} (1 - q^k)^24`, coefficientwise via finite truncations. -/
noncomputable def D : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff n (∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24)

/-- The Eisenstein series `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`. -/
noncomputable def E4 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- `q j(q) = E₄³ / D`. -/
noncomputable def qj : PowerSeries ℤ := E4 ^ 3 * invOfUnit D 1

/-- `a n` = coefficient of `qⁿ` in `j`, for `n ≥ 0`. -/
noncomputable def a (n : ℕ) : ℤ := coeff (n + 1) qj

end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521
open PowerSeries

private theorem coeff_two_mul_int (f g : PowerSeries ℤ) :
    coeff 2 (f*g) = constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * constantCoeff g := by
  have hh : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
  rw [coeff_mul, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply]
  ring

private theorem coeff_two_pow_int (f : PowerSeries ℤ) (hf : constantCoeff f = 1) (n : ℕ) :
    2 * coeff 2 (f^n) = 2 * (n : ℤ) * coeff 2 f +
      (n : ℤ) * ((n : ℤ)-1) * (coeff 1 f)^2 := by
  induction n with
  | zero => norm_num [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_two_mul_int, coeff_one_pow]
    simp only [map_pow, hf, one_pow, mul_one, one_mul, Nat.cast_succ]
    linear_combination ih

private lemma D1 : coeff 1 D = -24 := by
  unfold D
  rw [coeff_mk]
  norm_num [Finset.prod_range_succ, coeff_one_pow, map_sub, coeff_one, coeff_one_X]

private lemma D2 : coeff 2 D = 252 := by
  have hP : (∏ k ∈ Finset.range 2, (1-X^(k+1) : PowerSeries ℤ)^24) =
      (1-X : PowerSeries ℤ)^24 * (1-X^2 : PowerSeries ℤ)^24 := by
    simp [Finset.prod_range_succ]
  unfold D
  rw [coeff_mk, hP, coeff_two_mul_int]
  have hX1 : coeff 1 (1-X : PowerSeries ℤ) = -1 := by norm_num [coeff_one]
  have hX2 : coeff 2 (1-X : PowerSeries ℤ) = 0 := by norm_num [coeff_one, coeff_X]
  have hY1 : coeff 1 (1-X^2 : PowerSeries ℤ) = 0 := by norm_num [coeff_one, coeff_X_pow]
  have hY2 : coeff 2 (1-X^2 : PowerSeries ℤ) = -1 := by norm_num [coeff_one, coeff_X_pow]
  have hx : constantCoeff (1-X : PowerSeries ℤ) = 1 := by simp
  have hy : constantCoeff (1-X^2 : PowerSeries ℤ) = 1 := by simp
  have hx2 := coeff_two_pow_int _ hx 24
  have hy2 := coeff_two_pow_int _ hy 24
  norm_num [hX1, hX2, hY1, hY2] at hx2 hy2
  simp only [map_pow, hx, hy, one_pow, one_mul, mul_one, coeff_one_pow, hX1, hY1,
    mul_zero, add_zero]
  linarith

private lemma I0 : constantCoeff (invOfUnit D 1) = 1 := by simp

private lemma I1 : coeff 1 (invOfUnit D 1) = 24 := by
  have hh : Finset.antidiagonal 1 = {(0,1),(1,0)} := rfl
  rw [coeff_invOfUnit, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, I0, D1]

private lemma I2 : coeff 2 (invOfUnit D 1) = 324 := by
  have hh : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
  rw [coeff_invOfUnit, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, I0, I1, D1, D2]

private lemma E0 : constantCoeff E4 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, E4, coeff_mk]
  simp

private lemma E1 : coeff 1 E4 = 240 := by
  rw [E4, coeff_mk]
  norm_num [ArithmeticFunction.sigma_one]

private lemma E2 : coeff 2 E4 = 2160 := by
  have hsig : ArithmeticFunction.sigma 3 2 = 9 := by decide +kernel
  rw [E4, coeff_mk]
  norm_num [hsig]

theorem a_zero_exact : a 0 = 744 := by
  unfold a qj
  change coeff 1 (E4^3 * invOfUnit D 1) = _
  rw [coeff_one_mul, coeff_one_pow]
  norm_num [E0, E1, I0, I1]

theorem a_one_exact : a 1 = 196884 := by
  unfold a qj
  change coeff 2 (E4^3 * invOfUnit D 1) = _
  rw [coeff_two_mul_int, coeff_one_pow]
  have hh := coeff_two_pow_int E4 E0 3
  norm_num [E0, E1, E2, I0, I1, I2] at hh ⊢
  linarith

theorem sun_polynomial (hp : ∀ i, 0 < (a i : ℚ))
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc fun i => (a i : ℚ)
    0 ≤ ((T (n+1))^2 - T n * T (n+2)).coeff m :=
  JTruncations.trunc_logConcave _ hp hl n m

theorem sun_shifted_laurent (hp : ∀ i, 0 < (a i : ℚ))
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc (JTruncations.withPole fun i => (a i : ℚ))
    0 ≤ ((T (n+2))^2 - T (n+1) * T (n+3)).coeff m := by
  apply JTruncations.trunc_withPole_logConcave _ hp hl
  · norm_num [a_zero_exact]
  · norm_num [a_one_exact]

#print axioms sun_polynomial
#print axioms sun_shifted_laurent
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521
open PowerSeries
local notation "PS" => PowerSeries ℤ

private def Agree (N : ℕ) (f g : PS) : Prop :=
  ∀ m ≤ N, coeff m f = coeff m g

private theorem agree_mul {N : ℕ} {a b c d : PS}
    (h₁ : Agree N a b) (h₂ : Agree N c d) : Agree N (a*c) (b*d) := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_antidiagonal.mp hi
  rw [h₁ _ (by omega), h₂ _ (by omega)]

private theorem agree_pow {N : ℕ} {a b : PS} (h : Agree N a b) (k : ℕ) :
    Agree N (a^k) (b^k) := by
  induction k with
  | zero => intro m _; rfl
  | succ k ih => simpa only [pow_succ] using agree_mul ih h

private noncomputable def fac (i : ℕ) : PS := 1 - X^(i+1)

private theorem cFac (i : ℕ) : constantCoeff (fac i) = 1 := by
  simp [fac]

private theorem den_agree (N i : ℕ) (hi : N ≤ i) :
    Agree N (∏ k ∈ Finset.range i, fac k ^ 24)
            (∏ k ∈ Finset.range N, fac k ^ 24) := by
  induction i, hi using Nat.le_induction with
  | base => intro m _; rfl
  | succ i hi ih =>
    rw [Finset.prod_range_succ, ← mul_one (∏ k ∈ Finset.range N, fac k ^ 24)]
    apply agree_mul ih
    simpa only [one_pow] using agree_pow (N:=N) (a:=fac i) (b:=1)
      (by
        intro m hm
        show coeff m (1 - X^(i+1) : PS) = coeff m 1
        rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero]) 24

private theorem def_den_agree (N : ℕ) :
    Agree N D (∏ k ∈ Finset.range N, fac k ^ 24) := by
  intro m hm
  rw [D, coeff_mk]
  exact (den_agree m N hm m le_rfl).symm

private theorem ccD_pos : constantCoeff D = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk]
  simp

private noncomputable def geom (i : ℕ) : PS :=
  PowerSeries.mk fun m => if (i+1) ∣ m then 1 else 0

private theorem geom_nonneg (i m : ℕ) : 0 ≤ coeff m (geom i) := by
  rw [geom, coeff_mk]
  split_ifs <;> norm_num

private theorem geom_inverse (i : ℕ) : fac i * geom i = 1 := by
  ext m
  rw [fac, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  by_cases h : i+1 ≤ m
  · have hm : m ≠ 0 := by omega
    rw [if_pos h, if_neg hm, geom, coeff_mk, coeff_mk]
    have hd : (i+1 ∣ m-(i+1)) ↔ (i+1 ∣ m) := by
      exact Nat.dvd_sub_iff_left h (dvd_refl _)
    simp [hd]
  · rw [if_neg h, sub_zero, geom, coeff_mk]
    by_cases hm : m = 0
    · simp [hm]
    · have hnd : ¬ i+1 ∣ m := by
        intro hd
        exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
      rw [if_neg hm, if_neg hnd]

private theorem series_prod_inverse (N : ℕ) :
    (∏ k ∈ Finset.range N, fac k ^ 24) *
      (∏ k ∈ Finset.range N, geom k ^ 24) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp only [← mul_pow, geom_inverse, one_pow, Finset.prod_const_one]

private theorem inv_agree (N : ℕ) :
    Agree N (invOfUnit D 1) (∏ k ∈ Finset.range N, geom k ^ 24) := by
  let G := ∏ k ∈ Finset.range N, geom k ^ 24
  let I := invOfUnit D 1
  have h := agree_mul (def_den_agree N) (show Agree N G G from fun _ _ => rfl)
  change Agree N (D * G) ((∏ k ∈ Finset.range N, fac k ^ 24) * G) at h
  rw [show (∏ k ∈ Finset.range N, fac k ^ 24) * G = 1 from series_prod_inverse N] at h
  have h2 := agree_mul (show Agree N I I from fun _ _ => rfl) h
  have h3 : I * D = 1 := invOfUnit_mul _ _ (by simpa using ccD_pos)
  rw [← mul_assoc, h3, one_mul, mul_one] at h2
  exact fun m hm => (h2 m hm).symm

private theorem nonneg_mul {f g : PS} (hf : ∀ m, 0 ≤ coeff m f)
    (hg : ∀ m, 0 ≤ coeff m g) (m : ℕ) : 0 ≤ coeff m (f*g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

private theorem nonneg_pow {f : PS} (hf : ∀ m, 0 ≤ coeff m f) (n m : ℕ) :
    0 ≤ coeff m (f^n) := by
  induction n generalizing m with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact nonneg_mul ih hf m

private theorem geom_prod_nonneg (N m : ℕ) :
    0 ≤ coeff m (∏ k ∈ Finset.range N, geom k ^ 24) := by
  induction N generalizing m with
  | zero => rw [Finset.prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact nonneg_mul ih (nonneg_pow (geom_nonneg N) 24) m

private theorem invD_nonneg (m : ℕ) : 0 ≤ coeff m (invOfUnit D 1) := by
  rw [inv_agree m m le_rfl]
  exact geom_prod_nonneg m m

private theorem E4_positive (m : ℕ) : 0 < coeff m E4 := by
  rw [E4, coeff_mk]
  split_ifs with hm
  · norm_num
  · have h := ArithmeticFunction.sigma_pos 3 m hm
    exact mul_pos (by norm_num) (by exact_mod_cast h)

private theorem pos_mul_of_const {f g : PS} (hf : ∀ m, 0 < coeff m f)
    (hg : ∀ m, 0 ≤ coeff m g) (h0 : 0 < constantCoeff g) (m : ℕ) :
    0 < coeff m (f*g) := by
  rw [coeff_mul]
  have hmem : (m,0) ∈ Finset.antidiagonal m := by simp
  have hlo := Finset.single_le_sum (f:=fun x : ℕ × ℕ => coeff x.1 f * coeff x.2 g)
    (fun x _ => mul_nonneg (hf _).le (hg _)) hmem
  have hterm : 0 < coeff m f * coeff 0 g :=
    mul_pos (hf _) (by rwa [coeff_zero_eq_constantCoeff_apply])
  exact hterm.trans_le hlo

theorem a_positive (n : ℕ) : 0 < a n := by
  have hSq : ∀ m, 0 < coeff m (E4^2) := by
    intro m
    rw [pow_two]
    exact pos_mul_of_const E4_positive (fun k => (E4_positive k).le)
      (by rw [E0]; norm_num) m
  have hCube : ∀ m, 0 < coeff m (E4^3) := by
    intro m
    rw [show (3:ℕ) = 2+1 by decide, pow_succ]
    exact pos_mul_of_const hSq (fun k => (E4_positive k).le)
      (by rw [E0]; norm_num) m
  exact pos_mul_of_const hCube invD_nonneg (by rw [I0]; norm_num) (n+1)

theorem sun_polynomial_from_logConcavity
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc fun i => (a i : ℚ)
    0 ≤ ((T (n+1))^2 - T n * T (n+2)).coeff m :=
  sun_polynomial (fun i => by exact_mod_cast a_positive i) hl n m

theorem sun_shifted_laurent_from_logConcavity
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc (JTruncations.withPole fun i => (a i : ℚ))
    0 ≤ ((T (n+2))^2 - T (n+1) * T (n+3)).coeff m :=
  sun_shifted_laurent (fun i => by exact_mod_cast a_positive i) hl n m

#print axioms a_positive
#print axioms sun_polynomial_from_logConcavity
#print axioms sun_shifted_laurent_from_logConcavity
end OMA.S_oeis_a000521



open MeasureTheory Set

namespace JBessel

noncomputable def bPoly (u : ℝ) : ℝ := 1 - u/2 - u^2/8
noncomputable def clipped (u : ℝ) : ℝ := Real.sqrt (max 0 (1-u))

theorem clipped_error {u : ℝ} (hu : 0 ≤ u) :
    |clipped u - bPoly u| ≤ 3/8*u^3 := by
  rcases le_or_gt u 1 with h | h
  · have hs : (clipped u)^2 = 1-u := by
      unfold clipped
      rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    have hr : 0 ≤ clipped u := Real.sqrt_nonneg _
    have hu₂ : u^2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
    have hp : 3/8 ≤ bPoly u := by unfold bPoly; linarith
    have hu₃ : 0 ≤ u^3 := by positivity
    have hu₄ : u^4 ≤ u^3 := by
      rw [show (4:ℕ) = 3+1 by decide, pow_succ]
      exact mul_le_of_le_one_right hu₃ h
    have hsq : (bPoly u)^2 - (clipped u)^2 = u^3/8 + u^4/64 := by
      rw [hs, bPoly]
      ring
    have hd : 0 ≤ bPoly u - clipped u := by
      by_contra! hh
      have hh' := mul_pos (show 0 < clipped u - bPoly u by linarith)
        (show 0 < bPoly u + clipped u by linarith)
      nlinarith only [hh', hsq, hu₃, show 0 ≤ u^4 by positivity]
    rw [abs_of_nonpos (by linarith)]
    have hm := mul_le_mul_of_nonneg_right
      (show 3/8 ≤ bPoly u + clipped u by linarith) hd
    nlinarith only [hm, hsq, hu₄]
  · have hr : clipped u = 0 := by
      unfold clipped
      rw [max_eq_left (by linarith), Real.sqrt_zero]
    have hu₂ : 1 ≤ u^2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h.le)]
    have h22 : u^2 ≤ u^3 := by
      rw [show (3:ℕ) = 2+1 by decide, pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg u) h.le
    rw [hr, zero_sub, abs_neg]
    apply abs_le.mpr
    constructor <;> unfold bPoly
    · nlinarith only [sq_nonneg (u-1), h22]
    · nlinarith only [h, hu₂, h22]

noncomputable def weight (s : ℝ) : ℝ := Real.exp (-s) * Real.sqrt s

theorem weight_moment (m : ℕ) :
    (∫ s in Ioi (0 : ℝ), weight s * s^m) = Real.Gamma ((m : ℝ) + 3/2) := by
  rw [Real.Gamma_eq_integral (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs₀ : 0 < s := hs
  have he : (m : ℝ) + 3/2 - 1 = 1/2 + m := by ring
  dsimp only
  rw [he, Real.rpow_add hs₀, Real.rpow_natCast, ← Real.sqrt_eq_rpow, weight]
  ring

theorem gamma_three_half_pos : 0 < Real.Gamma (3/2) :=
  Real.Gamma_pos_of_pos (by norm_num)

theorem gamma_five_halves :
    Real.Gamma (5/2) = (3/2) * Real.Gamma (3/2) := by
  rw [show (5/2 : ℝ) = 3/2+1 by norm_num, Real.Gamma_add_one (by norm_num)]

theorem gamma_seven_halves :
    Real.Gamma (7/2) = (15/4) * Real.Gamma (3/2) := by
  rw [show (7/2 : ℝ) = 5/2+1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_five_halves]
  ring

theorem gamma_nine_halves :
    Real.Gamma (9/2) = (105/8) * Real.Gamma (3/2) := by
  rw [show (9/2 : ℝ) = 7/2+1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_seven_halves]
  ring

#print axioms clipped_error
#print axioms weight_moment
#print axioms gamma_nine_halves
end JBessel

namespace JBessel

private theorem int_moment (m : ℕ) :
    IntegrableOn (fun s : ℝ => weight s * s^m) (Ioi 0) := by
  by_contra h
  have hh := integral_undef h
  rw [weight_moment] at hh
  exact (Real.Gamma_pos_of_pos (by positivity)).ne' hh

noncomputable def clippedIntegral (z : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), weight s * clipped (s/(2*z))) / Real.Gamma (3/2)

theorem clippedIntegral_error {z : ℝ} (hz : 0 < z) :
    |clippedIntegral z - (1-3/(8*z)-15/(128*z^2))| ≤ 315/(512*z^3) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f : ℝ → ℝ := fun s => weight s * clipped (s/(2*z))
  let g : ℝ → ℝ := fun s => weight s * bPoly (s/(2*z))
  let B : ℝ := 3/(64*z^3)
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hfcont : Continuous f := by unfold f weight clipped; fun_prop
  have hfi : Integrable f μ := by
    have h0 := int_moment 0
    simp only [pow_zero, mul_one] at h0
    change Integrable weight μ at h0
    refine h0.mono hfcont.aestronglyMeasurable ?_
    filter_upwards [ha] with s hs
    have hw : 0 ≤ weight s := by unfold weight; positivity
    have hq : clipped (s/(2*z)) ≤ 1 := by
      unfold clipped
      have hh : max 0 (1-s/(2*z)) ≤ (1:ℝ) :=
        max_le (by norm_num) (by linarith [div_nonneg hs.le (show 0 ≤ 2*z by positivity)])
      simpa using Real.sqrt_le_sqrt hh
    have hq₀ : 0 ≤ clipped (s/(2*z)) := Real.sqrt_nonneg _
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg hq₀]
    exact mul_le_of_le_one_right hw hq
  let f₀ : ℝ → ℝ := weight
  let f₁ : ℝ → ℝ := fun s => (1/(4*z)) * (weight s * s^1)
  let f₂ : ℝ → ℝ := fun s => (1/(32*z^2)) * (weight s * s^2)
  have heq : g = fun s => f₀ s - f₁ s - f₂ s := by
    funext s
    dsimp [g, f₀, f₁, f₂, bPoly]
    field_simp
    ring
  have hi₀ : Integrable f₀ μ := by
    have h0 := int_moment 0
    simp only [pow_zero, mul_one] at h0
    exact h0
  have hi₁ : Integrable f₁ μ := (int_moment 1).const_mul _
  have hi₂ : Integrable f₂ μ := (int_moment 2).const_mul _
  have hgi : Integrable g μ := by rw [heq]; exact (hi₀.sub hi₁).sub hi₂
  have hgm : (∫ s, g s ∂μ) =
      (1-3/(8*z)-15/(128*z^2)) * Real.Gamma (3/2) := by
    rw [heq]
    change (∫ s, (f₀-f₁) s - f₂ s ∂μ) = _
    rw [integral_sub (hi₀.sub hi₁) hi₂]
    change (∫ s, f₀ s - f₁ s ∂μ) - (∫ s, f₂ s ∂μ) = _
    rw [integral_sub hi₀ hi₁]
    have h0 := weight_moment 0
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at h0
    change (∫ s, weight s ∂μ) - (∫ s, f₁ s ∂μ) - (∫ s, f₂ s ∂μ) = _
    rw [h0]
    unfold f₁ f₂
    rw [integral_const_mul, integral_const_mul]
    change Real.Gamma (3/2) - (1/(4*z)) * (∫ s in Ioi (0:ℝ), weight s * s^1) -
      (1/(32*z^2)) * (∫ s in Ioi (0:ℝ), weight s * s^2) = _
    rw [weight_moment, weight_moment]
    norm_num
    rw [gamma_five_halves, gamma_seven_halves]
    ring
  have hnorm : |(∫ s, f s ∂μ) - (∫ s, g s ∂μ)| ≤ B * Real.Gamma (9/2) := by
    rw [← integral_sub hfi hgi]
    have hbnd : (fun s => ‖f s - g s‖) ≤ᵐ[μ] fun s => B * (weight s * s^3) := by
      filter_upwards [ha] with s hs
      have hw : 0 ≤ weight s := by unfold weight; positivity
      have h := clipped_error (div_nonneg hs.le (show 0 ≤ 2*z by positivity))
      change ‖f s - g s‖ ≤ _
      rw [show f s - g s = weight s * (clipped (s/(2*z)) - bPoly (s/(2*z))) by
        dsimp [f,g]; ring, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
      dsimp [B]
      field_simp
      ring
    have hI : Integrable (fun s => B * (weight s * s^3)) μ := (int_moment 3).const_mul _
    calc
      _ = ‖∫ s, f s - g s ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s, ‖f s - g s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, B * (weight s * s^3) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI hbnd
      _ = B * Real.Gamma (9/2) := by
        rw [integral_const_mul]
        have h := weight_moment 3
        norm_num at h
        rw [h]
  have hG := gamma_three_half_pos
  change |(∫ s, f s ∂μ) / Real.Gamma (3/2) - (1-3/(8*z)-15/(128*z^2))| ≤ _
  rw [show (∫ s, f s ∂μ) / Real.Gamma (3/2) - (1-3/(8*z)-15/(128*z^2)) =
      ((∫ s, f s ∂μ) - (∫ s, g s ∂μ)) / Real.Gamma (3/2) by
        rw [hgm]; field_simp]
  rw [abs_div, abs_of_pos hG]
  refine (div_le_div_of_nonneg_right hnorm hG.le).trans_eq ?_
  rw [gamma_nine_halves]
  dsimp [B]
  field_simp
  ring

#print axioms clippedIntegral_error
end JBessel

namespace JBessel

noncomputable def poissonI₁ (z : ℝ) : ℝ :=
  (z / Real.pi) * ∫ t in (-1:ℝ)..1, Real.exp (z*t) * Real.sqrt (1-t^2)

theorem gamma_three_half : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem poissonI₁_eq_clippedIntegral {z : ℝ} (hz : 0 < z) :
    poissonI₁ z = Real.exp z / Real.sqrt (2*Real.pi*z) * clippedIntegral z := by
  let f : ℝ → ℝ := fun t => Real.exp (z*t) * Real.sqrt (1-t^2)
  let w : ℝ → ℝ := fun s => weight s * clipped (s/(2*z))
  let C : ℝ := Real.exp z * Real.sqrt (2/z)
  have hc : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz.ne')
  have hleft : -z⁻¹ * 0 + 1 = 1 := by ring
  have hright : -z⁻¹ * (2*z) + 1 = -1 := by field_simp; ring
  have hA := intervalIntegral.integral_comp_mul_add
    (a := 0) (b := 2*z) f (c := -z⁻¹) hc 1
  rw [hleft, hright, intervalIntegral.integral_symm (f := f) (-1) 1] at hA
  simp only [inv_neg, inv_inv, smul_eq_mul, neg_mul_neg] at hA
  have hz2 : 0 ≤ 2*z := by positivity
  have hint : (∫ s in (0:ℝ)..(2*z), f (-z⁻¹*s + 1)) = C * ∫ s in Ioi (0:ℝ), w s := by
    rw [intervalIntegral.integral_of_le hz2, ← integral_const_mul]
    have hset : (∫ s in Ioi (0:ℝ), C * w s) = ∫ s in Ioc (0:ℝ) (2*z), C * w s := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1)
      intro s hs
      have hs0 : 0 < s := hs.1
      have hs2 : 2*z < s := by
        by_contra! hab
        exact hs.2 ⟨hs0, hab⟩
      have hc0 : clipped (s/(2*z)) = 0 := by
        unfold clipped
        have h1 : 1 ≤ s/(2*z) := (le_div_iff₀ (by positivity)).2 (by linarith)
        rw [max_eq_left (by linarith), Real.sqrt_zero]
      simp [w, hc0]
    rw [hset]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs2 : s ≤ 2*z := hs.2
    have hup : s/(2*z) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hprod : 1 - (-z⁻¹*s+1)^2 =
        (2/z) * (s * max 0 (1-s/(2*z))) := by
      rw [max_eq_right (by linarith)]
      field_simp
      ring
    have he : z*(-z⁻¹*s+1) = z-s := by field_simp; ring
    change f (-z⁻¹*s+1) = C*w s
    unfold f C w weight clipped
    rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ 2/z),
      Real.sqrt_mul hs0.le, he, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hint] at hA
  have hπ := Real.pi_pos
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hπ
  have hsZ : 0 < Real.sqrt (2*Real.pi*z) := by positivity
  have hsprod : Real.sqrt (2/z) * Real.sqrt (2*Real.pi*z) = 2*Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/z)]
    have he : (2/z)*(2*Real.pi*z) = 4*Real.pi := by field_simp; ring
    rw [he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hpref : Real.sqrt (2/z) / Real.pi =
      1 / (Real.sqrt (2*Real.pi*z) * Real.Gamma (3/2)) := by
    rw [gamma_three_half]
    apply (div_eq_div_iff hπ.ne' (by positivity)).2
    calc
      _ = (Real.sqrt (2/z)*Real.sqrt (2*Real.pi*z)) * (Real.sqrt Real.pi / 2) := by ring
      _ = _ := by rw [hsprod]; nlinarith [Real.sq_sqrt hπ.le]
  have hq : (∫ t in (-1:ℝ)..1, f t) = (C * ∫ s in Ioi (0:ℝ), w s) / z := by
    apply (eq_div_iff hz.ne').2
    simpa only [mul_comm] using hA.symm
  change (z / Real.pi) * (∫ t in (-1:ℝ)..1, f t) =
    Real.exp z / Real.sqrt (2*Real.pi*z) * ((∫ s in Ioi (0:ℝ), w s) / Real.Gamma (3/2))
  rw [hq]
  dsimp only [C]
  calc
    _ = (Real.sqrt (2/z) / Real.pi) * (Real.exp z * ∫ s in Ioi (0:ℝ), w s) := by
      field_simp
    _ = _ := by rw [hpref]; ring

theorem poissonI₁_normalized_error {z : ℝ} (hz : 0 < z) :
    |poissonI₁ z / (Real.exp z / Real.sqrt (2*Real.pi*z)) -
      (1-3/(8*z)-15/(128*z^2))| ≤ 315/(512*z^3) := by
  have hπ := Real.pi_pos
  have hpos : 0 < Real.exp z / Real.sqrt (2*Real.pi*z) := by positivity
  rw [poissonI₁_eq_clippedIntegral hz, mul_div_cancel_left₀ _ hpos.ne']
  exact clippedIntegral_error hz

theorem poissonI₁_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ poissonI₁ z := by
  unfold poissonI₁
  apply mul_nonneg (div_nonneg hz Real.pi_pos.le)
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)

theorem poissonI₁_le {z : ℝ} (hz : 0 ≤ z) :
    poissonI₁ z ≤ (z/2) * Real.exp z := by
  let f : ℝ → ℝ := fun t => Real.exp (z*t) * Real.sqrt (1-t^2)
  let g : ℝ → ℝ := fun t => Real.exp z * Real.sqrt (1-t^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (-1 : ℝ)) (b := 1)
    (by norm_num) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2)]))
      (Real.sqrt_nonneg _))
  have hπ := Real.pi_pos
  calc
    _ ≤ (z/Real.pi) * ∫ t in (-1:ℝ)..1, g t :=
      mul_le_mul_of_nonneg_left h (div_nonneg hz hπ.le)
    _ = _ := by
      unfold g
      rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
      field_simp

#print axioms poissonI₁_le
#print axioms poissonI₁_eq_clippedIntegral
#print axioms poissonI₁_normalized_error
end JBessel

namespace JBessel

noncomputable def radTerm (A : ℕ → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  A (j+2) / ((j : ℝ)+2) * poissonI₁ (z/((j : ℝ)+2))

noncomputable def radWeight (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  |A (j+2)| / ((j : ℝ)+2)^2

theorem radTerm_le {A : ℕ → ℝ} {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    |radTerm A z j| ≤ ((z/2) * Real.exp (z/2)) * radWeight A j := by
  let k : ℝ := (j : ℝ)+2
  have hk : 0 < k := by dsimp [k]; positivity
  have hk2 : 2 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hzdiv : 0 ≤ z/k := div_nonneg hz hk.le
  have harg : z/k ≤ z/2 := div_le_div_of_nonneg_left hz (by norm_num) hk2
  have h : poissonI₁ (z/k) ≤ (z/k/2) * Real.exp (z/2) :=
    (poissonI₁_le hzdiv).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))
  change |A (j+2) / k * poissonI₁ (z/k)| ≤
    ((z/2)*Real.exp (z/2)) * (|A (j+2)|/k^2)
  rw [abs_mul, abs_div, abs_of_pos hk, abs_of_nonneg (poissonI₁_nonneg hzdiv)]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg (abs_nonneg _) hk.le)).trans_eq ?_
  field_simp

theorem radTail_bound {A : ℕ → ℝ} {z M : ℝ} (hz : 0 ≤ z)
    (hS : Summable (radWeight A)) (hM : (∑' j, radWeight A j) ≤ M) :
    Summable (fun j => |radTerm A z j|) ∧
      |∑' j, radTerm A z j| ≤ ((z/2)*Real.exp (z/2)) * M := by
  let B : ℝ := (z/2)*Real.exp (z/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : Summable (fun j => B * radWeight A j) := hS.mul_left _
  have habs : Summable (fun j => |radTerm A z j|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (radTerm_le hz) hsum
  refine ⟨habs, ?_⟩
  have hn : Summable (fun j => ‖radTerm A z j‖) := by simpa only [Real.norm_eq_abs] using habs
  calc
    _ ≤ (∑' j, |radTerm A z j|) := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ (∑' j, B * radWeight A j) := habs.tsum_le_tsum (radTerm_le hz) hsum
    _ = B * ∑' j, radWeight A j := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hM hB

#print axioms radTail_bound

end JBessel

namespace JBessel

private theorem exp_base_lower : 1700000 < Real.exp (72/5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 72/5) 23
  refine lt_of_lt_of_le ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem envelope_monotone {t : ℝ} (ht : 12/5 ≤ t) :
    t ^ (9/2:ℝ) * Real.exp (-6*t) ≤
      (12/5:ℝ) ^ (9/2:ℝ) * Real.exp (-(72/5)) := by
  have ht0 : 0 < t := by linarith
  have hb : (0:ℝ) < 12/5 := by norm_num
  have h := Real.log_le_sub_one_of_pos (div_pos ht0 hb)
  rw [Real.log_div ht0.ne' hb.ne'] at h
  have halg : t/(12/5) = (5/12)*t := by ring
  rw [halg] at h
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem base_power_le : (12/5:ℝ) ^ (9/2:ℝ) ≤ 57 := by
  have hb : (0:ℝ) < 12/5 := by norm_num
  have hs : Real.sqrt (12/5) ≤ (8/5:ℝ) := by
    have h := Real.sq_sqrt hb.le
    have hn := Real.sqrt_nonneg (12/5)
    nlinarith
  rw [show (9/2:ℝ) = ((4:ℕ):ℝ)+1/2 by norm_num, Real.rpow_add hb,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [show (12/5:ℝ)^4 = 20736/625 by norm_num]
  linarith

theorem rad_exponential_constant {n : ℝ} (hn : 6 ≤ n) :
    200 * Real.pi^2 * Real.sqrt 2 * n ^ (9/4:ℝ) *
      Real.exp (-(2 * Real.pi * Real.sqrt n)) < 94/1000 := by
  have hn0 : 0 ≤ n := by linarith
  let t := Real.sqrt n
  have ht : 12/5 ≤ t := by
    have hs : t^2 = n := Real.sq_sqrt hn0
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith
  have ht0 : 0 < t := by linarith
  have hpow : n ^ (9/4:ℝ) = t ^ (9/2:ℝ) := by
    unfold t
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0]
    norm_num
  have hpi : Real.pi ≤ (22/7:ℝ) := by linarith [Real.pi_lt_d20]
  have hs : Real.sqrt 2 ≤ (99/70:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hps : Real.pi^2 ≤ (22/7:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le hpi 2
  have hcoef : 200 * Real.pi^2 * Real.sqrt 2 ≤ (2800:ℝ) := by
    calc
      _ ≤ 200 * (22/7:ℝ)^2 * (99/70:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have he : Real.exp (-(2*Real.pi*t)) ≤ Real.exp (-6*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) ht0.le]
  have hebase : Real.exp (-(72/5)) < 1 / 1700000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) exp_base_lower
  have htpow : 0 ≤ t ^ (9/2:ℝ) := by positivity
  change 200 * Real.pi^2 * Real.sqrt 2 * n ^ (9/4:ℝ) *
    Real.exp (-(2 * Real.pi * t)) < 94/1000
  rw [hpow]
  calc
    _ ≤ 2800 * (t ^ (9/2:ℝ) * Real.exp (-6*t)) := by
      rw [← mul_assoc]
      have h := mul_le_mul_of_nonneg_left he htpow
      calc
        _ ≤ 2800 * t ^ (9/2:ℝ) * Real.exp (-(2*Real.pi*t)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef htpow) (Real.exp_pos _).le
        _ ≤ _ := by
          simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2800 by norm_num)
    _ ≤ 2800 * ((12/5:ℝ) ^ (9/2:ℝ) * Real.exp (-(72/5))) :=
      mul_le_mul_of_nonneg_left (envelope_monotone ht) (by norm_num)
    _ ≤ 2800 * (57 * (1/1700000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul base_power_le hebase.le (Real.exp_pos _).le (by norm_num)
    _ < _ := by norm_num

#print axioms rad_exponential_constant
end JBessel




namespace JTwoTerm

private theorem log_sub_le_on_half {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    Real.log a - Real.log b ≤ 2 * |a - b| := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  rw [← Real.log_div ha₀.ne' hb₀.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)).trans ?_
  rw [div_sub_one hb₀.ne']
  apply (div_le_iff₀ hb₀).2
  have h₁ := le_abs_self (a - b)
  have h₂ := mul_nonneg (abs_nonneg (a - b)) (show 0 ≤ 2 * b - 1 by linarith)
  nlinarith only [h₁, h₂]

theorem abs_log_sub_le_twice_abs_sub {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  refine abs_le.mpr ⟨?_, log_sub_le_on_half ha hb⟩
  have h := log_sub_le_on_half hb ha
  rw [abs_sub_comm b a] at h
  linarith

/-- Converts a relative coefficient error to an error for its logarithm. -/
theorem scaled_log_error {c S d ε : ℝ} (hS : 0 < S) (hd : 9 / 10 ≤ d)
    (hε : ε ≤ 2 / 5) (h : |c - S * d| ≤ S * ε) :
    |Real.log c - Real.log (S * d)| ≤ 2 * ε := by
  have hnorm : |c / S - d| ≤ ε := by
    have heq : c / S - d = (c - S * d) / S := by field_simp
    rw [heq, abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).2 (by simpa only [mul_comm] using h)
  have hc : 1 / 2 ≤ c / S := by
    have hh := (abs_le.mp hnorm).1
    linarith
  have hd₀ : 0 < d := by linarith
  have hc₀ : 0 < c := (div_pos_iff_of_pos_right hS).mp (by linarith)
  have hlog := abs_log_sub_le_twice_abs_sub hc (show 1 / 2 ≤ d by linarith)
  rw [Real.log_div hc₀.ne' hS.ne'] at hlog
  rw [Real.log_mul hS.ne' hd₀.ne']
  rw [show Real.log c - (Real.log S + Real.log d) =
      Real.log c - Real.log S - Real.log d by ring]
  exact hlog.trans (by linarith)

noncomputable def liPoly (x : ℝ) : ℝ :=
  let u := (Real.sqrt x)⁻¹
  1 - 3 / (32 * Real.pi) * u - 15 / (2048 * Real.pi ^ 2) * u ^ 2

noncomputable def liScale (x : ℝ) : ℝ :=
  Real.exp (4 * Real.pi * Real.sqrt x) / (Real.sqrt 2 * x ^ (3 / 4 : ℝ))

theorem liPoly_lower {x : ℝ} (hx : 6 ≤ x) : 9 / 10 ≤ liPoly x := by
  have hs : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ x by linarith)
  have hu : (Real.sqrt x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hu₀ : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  have hp := Real.pi_gt_three
  have hp₀ : 0 < Real.pi := by linarith
  have hpi (k : ℕ) : (3 : ℝ)^k ≤ Real.pi^k :=
    pow_le_pow_left₀ (by norm_num) hp.le _
  have hb₁ : 3 / (32 * Real.pi) ≤ (4 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hb₂ : 15 / (2048 * Real.pi ^ 2) ≤ (1 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have h := hpi 2
    norm_num at h
    linarith
  have hpow (k : ℕ) : ((Real.sqrt x)⁻¹)^k ≤ 1 := by
    simpa using pow_le_pow_left₀ hu₀ hu k
  unfold liPoly
  dsimp only
  have h₁ := (mul_le_of_le_one_right (show 0 ≤ 3 / (32 * Real.pi) by positivity) hu).trans hb₁
  have h₂ := (mul_le_of_le_one_right (show 0 ≤ 15 / (2048 * Real.pi ^ 2) by positivity) (hpow 2)).trans hb₂
  linarith

noncomputable def liLogModel (x : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt x - (1 / 2) * Real.log 2 - (3 / 4) * Real.log x +
    Real.log (liPoly x)

theorem li_log_model_eq {x : ℝ} (hx : 6 ≤ x) :
    Real.log (liScale x * liPoly x) = liLogModel x := by
  have hx₀ : 0 < x := by linarith
  have hl := liPoly_lower hx
  have hd : 0 < liPoly x := by linarith
  have hS : 0 < liScale x := by unfold liScale; positivity
  rw [Real.log_mul hS.ne' hd.ne']
  unfold liScale liLogModel
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow (2 : ℝ),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hx₀]
  ring

end JTwoTerm


open Set

namespace JTwoTerm

/-- Curvature controls the centered second difference at unit spacing. -/
theorem second_diff_le_neg_of_hasDerivAt2 {F F₁ F₂ : ℝ → ℝ} {n K : ℝ}
    (hF : ContinuousOn F (Icc (n - 1) (n + 1)))
    (h₁ : ∀ x ∈ Ioo (n - 1) (n + 1), HasDerivAt F (F₁ x) x)
    (h₂ : ∀ x ∈ Ioo (n - 1) (n + 1), HasDerivAt F₁ (F₂ x) x)
    (hK : ∀ x ∈ Ioo (n - 1) (n + 1), F₂ x ≤ -K) :
    F (n + 1) - 2 * F n + F (n - 1) ≤ -K := by
  let G : ℝ → ℝ := fun x => F x + (K / 2) * x ^ 2
  let G₁ : ℝ → ℝ := fun x => F₁ x + K * x
  let G₂ : ℝ → ℝ := fun x => F₂ x + K
  have hc : ContinuousOn G (Icc (n - 1) (n + 1)) := by
    exact hF.add (by fun_prop)
  have hg₁ (x : ℝ) (hx : x ∈ Ioo (n - 1) (n + 1)) :
      HasDerivAt G (G₁ x) x := by
    have hq : HasDerivAt (fun y : ℝ => (K / 2) * y ^ 2) (K * x) x := by
      have hh : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      exact (hh.const_mul (K / 2)).congr_deriv (by ring)
    exact (h₁ x hx).add hq
  have hg₂ (x : ℝ) (hx : x ∈ Ioo (n - 1) (n + 1)) :
      HasDerivAt G₁ (G₂ x) x := by
    have hq : HasDerivAt (fun y : ℝ => K * y) K x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul K
    exact (h₂ x hx).add hq
  have hconc : ConcaveOn ℝ (Icc (n - 1) (n + 1)) G := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := G₁) (f'' := G₂) hc ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg₁ x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg₂ x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      change F₂ x + K ≤ 0
      linarith [hK x hx]
  have hLR : n - 1 ≤ n + 1 := by linarith
  have hm : (1 / 2 : ℝ) • G (n - 1) + (1 / 2 : ℝ) • G (n + 1) ≤
      G ((1 / 2 : ℝ) • (n - 1) + (1 / 2 : ℝ) • (n + 1)) := by
    exact hconc.2 (left_mem_Icc.mpr hLR) (right_mem_Icc.mpr hLR)
      (by norm_num) (by norm_num) (by norm_num)
  have hn : (1 / 2 : ℝ) • (n - 1) + (1 / 2 : ℝ) • (n + 1) = n := by
    simp only [smul_eq_mul]
    ring
  rw [hn] at hm
  simp only [smul_eq_mul, G] at hm
  have hq : (K / 2) * (n + 1)^2 - 2 * ((K / 2) * n^2) +
      (K / 2) * (n - 1)^2 = K := by ring
  linarith

/-- Adding an error with a small enough three-point budget preserves negative curvature. -/
theorem second_diff_neg_of_error_budget {F L : ℝ → ℝ} {n K EL EM ER : ℝ}
    (hF : F (n + 1) - 2 * F n + F (n - 1) ≤ -K)
    (hL : |L (n - 1) - F (n - 1)| ≤ EL)
    (hM : |L n - F n| ≤ EM)
    (hR : |L (n + 1) - F (n + 1)| ≤ ER)
    (hbudget : ER + 2 * EM + EL < K) :
    L (n + 1) - 2 * L n + L (n - 1) < 0 := by
  have huL := (abs_le.mp hL).2
  have hlM := (abs_le.mp hM).1
  have huR := (abs_le.mp hR).2
  linarith

/-- A rational error envelope sufficient for every center in the analytic range. -/
theorem inverse_square_budget {n : ℝ} (hn : 7 ≤ n) :
    4 / (10000 * (n - 1)^2) < 1 / (n + 1)^2 := by
  have h₀ : 0 < n - 1 := by linarith
  have h₁ : 0 < n + 1 := by linarith
  have hsq : (n + 1)^2 ≤ 4 * (n - 1)^2 := by
    have hab : n + 1 ≤ 2 * (n - 1) := by linarith
    have hh := mul_self_le_mul_self h₁.le hab
    nlinarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hp := sq_pos_of_pos h₀
  nlinarith

/-- A positive sequence with a sufficiently accurate logarithmic approximation. -/
theorem strict_log_concave_of_approx {F c : ℝ → ℝ} {n K EL EM ER : ℝ}
    (hcL : 0 < c (n - 1)) (hcM : 0 < c n) (hcR : 0 < c (n + 1))
    (hF : F (n + 1) - 2 * F n + F (n - 1) ≤ -K)
    (hL : |Real.log (c (n - 1)) - F (n - 1)| ≤ EL)
    (hM : |Real.log (c n) - F n| ≤ EM)
    (hR : |Real.log (c (n + 1)) - F (n + 1)| ≤ ER)
    (hbudget : ER + 2 * EM + EL < K) :
    c (n - 1) * c (n + 1) < c n ^ 2 := by
  have hh := second_diff_neg_of_error_budget (L := fun x => Real.log (c x))
    hF hL hM hR hbudget
  apply (Real.log_lt_log_iff (mul_pos hcL hcR) (pow_pos hcM 2)).mp
  rw [Real.log_mul hcL.ne' hcR.ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

#print axioms second_diff_le_neg_of_hasDerivAt2
#print axioms second_diff_neg_of_error_budget
#print axioms inverse_square_budget
#print axioms strict_log_concave_of_approx

end JTwoTerm

namespace JTwoTerm
open Set

noncomputable def u (x : ℝ) : ℝ := (Real.sqrt x)⁻¹
private noncomputable def A : ℝ := 3 / (32 * Real.pi)
private noncomputable def B : ℝ := 15 / (2048 * Real.pi ^ 2)

private theorem u_pos {x : ℝ} (hx : 0 < x) : 0 < u x := by
  exact inv_pos.mpr (Real.sqrt_pos.2 hx)

private theorem u_sq {x : ℝ} (hx : 0 ≤ x) : (u x)^2 = x⁻¹ := by
  rw [u, inv_pow, Real.sq_sqrt hx]

private theorem u_le_one {x : ℝ} (hx : 1 ≤ x) : u x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  simpa using Real.sqrt_le_sqrt hx

private theorem hasDerivAt_u {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (-(1/2 : ℝ) * (u x)^3) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  apply ((Real.hasDerivAt_sqrt hx.ne').inv hs).congr_deriv
  unfold u
  field_simp

theorem hasDerivAt_u_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (u t)^k) (-(k : ℝ)/2 * (u x)^(k+2)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k =>
    apply ((hasDerivAt_u hx).fun_pow (k+1)).congr_deriv
    have hh : k+1-1 = k := by omega
    rw [hh]
    simp only [Nat.cast_succ, pow_succ]
    ring

noncomputable def liPoly₁ (x : ℝ) : ℝ :=
  A/2*(u x)^3 + B*(u x)^4

noncomputable def liPoly₂ (x : ℝ) : ℝ :=
  -(3*A/4*(u x)^5 + 2*B*(u x)^6)

theorem hasDerivAt_liPoly {x : ℝ} (hx : 0 < x) :
    HasDerivAt liPoly (liPoly₁ x) x := by
  have hA := (hasDerivAt_u_pow 1 hx).const_mul A
  have hB := (hasDerivAt_u_pow 2 hx).const_mul B
  have hh := ((hasDerivAt_const x (1:ℝ)).sub hA).sub hB
  have ht : HasDerivAt
      (fun y => 1 - A*(u y)^1 - B*(u y)^2)
      (liPoly₁ x) x := by
    refine hh.congr_deriv ?_
    unfold liPoly₁
    norm_num
    ring
  unfold liPoly
  simpa only [A, B, u, pow_one] using ht

theorem hasDerivAt_liPoly₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt liPoly₁ (liPoly₂ x) x := by
  have hA := (hasDerivAt_u_pow 3 hx).const_mul (A/2)
  have hB := (hasDerivAt_u_pow 4 hx).const_mul B
  apply (hA.add hB).congr_deriv
  unfold liPoly₂
  norm_num
  ring

theorem liPoly₂_nonpos {x : ℝ} (hx : 0 < x) : liPoly₂ x ≤ 0 := by
  have hu := u_pos hx
  have hp := Real.pi_pos
  unfold liPoly₂ A B
  exact neg_nonpos.mpr (by positivity)

noncomputable def liModel₁ (x : ℝ) : ℝ :=
  (2*Real.pi)*u x - (3/4)*(u x)^2 + liPoly₁ x / liPoly x

noncomputable def liModel₂ (x : ℝ) : ℝ :=
  -Real.pi*(u x)^3 + (3/4)*(u x)^4 +
    (liPoly₂ x * liPoly x - liPoly₁ x ^ 2) / liPoly x ^ 2

theorem hasDerivAt_liLogModel {x : ℝ} (hx : 6 ≤ x) :
    HasDerivAt liLogModel (liModel₁ x) x := by
  have hx₀ : 0 < x := by linarith
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx₀).ne'
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hS := (Real.hasDerivAt_sqrt hx₀.ne').const_mul (4*Real.pi)
  have hC := hasDerivAt_const x ((1/2 : ℝ)*Real.log 2)
  have hX := (Real.hasDerivAt_log hx₀.ne').const_mul (3/4)
  have hD := (hasDerivAt_liPoly hx₀).log hd.ne'
  apply (((hS.sub hC).sub hX).add hD).congr_deriv
  rw [liModel₁, u_sq hx₀.le]
  unfold u
  field_simp
  ring

theorem hasDerivAt_liModel₁ {x : ℝ} (hx : 6 ≤ x) :
    HasDerivAt liModel₁ (liModel₂ x) x := by
  have hx₀ : 0 < x := by linarith
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hS := (hasDerivAt_u hx₀).const_mul (2*Real.pi)
  have hX := (hasDerivAt_u_pow 2 hx₀).const_mul (3/4)
  have hD := (hasDerivAt_liPoly₁ hx₀).div (hasDerivAt_liPoly hx₀) hd.ne'
  apply ((hS.sub hX).add hD).congr_deriv
  unfold liModel₂
  norm_num
  ring

theorem liModel₂_curvature {x y : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) :
    liModel₂ x ≤ -(2 / (Real.sqrt y)^3) := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hs₀ := u_pos hx₀
  have hs := u_le_one (show 1 ≤ x by linarith)
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hlog : (liPoly₂ x * liPoly x - liPoly₁ x ^ 2) / liPoly x ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (liPoly₂_nonpos hx₀) hd.le).trans (sq_nonneg _))
  have hpow : (u x)^4 ≤ (u x)^3 := by
    rw [pow_succ (u x) 3]
    exact mul_le_of_le_one_right (by positivity) hs
  have hpi : 3*(u x)^3 ≤ Real.pi*(u x)^3 :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have hK : 1 / (Real.sqrt y)^3 ≤ (u x)^3 := by
    rw [u, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy) 3)
  rw [show -(2 / (Real.sqrt y)^3) = -2 * (1 / (Real.sqrt y)^3) by ring]
  unfold liModel₂
  nlinarith only [hlog, hpow, hpi, hK, show 0 ≤ (u x)^3 by positivity]

#print axioms hasDerivAt_liLogModel
#print axioms hasDerivAt_liModel₁
#print axioms liModel₂_curvature
end JTwoTerm

namespace JTwoTerm


/-- The weaker coefficient estimate sufficient for the two-term model. -/
def TwoTermEstimate (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    |c n / liScale n - liPoly n| ≤ (95/1000) / (Real.sqrt (n:ℝ))^3

theorem twoTerm_log_error {c : ℕ → ℝ} (h : TwoTermEstimate c) {n : ℕ} (hn : 6 ≤ n) :
    |Real.log (c n) - liLogModel n| ≤ (1/5) / (Real.sqrt (n:ℝ))^3 := by
  have hx : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0:ℝ) < n := by linarith
  have hS : 0 < liScale n := by unfold liScale; positivity
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  have hcub : 1 ≤ (Real.sqrt (n:ℝ))^3 := by
    simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hs 3
  have he : (95/1000:ℝ)/(Real.sqrt (n:ℝ))^3 ≤ 2/5 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hh := h n hn
  rw [show c n / liScale n - liPoly n = (c n-liScale n*liPoly n)/liScale n by field_simp,
    abs_div, abs_of_pos hS] at hh
  have hb := (div_le_iff₀ hS).mp hh
  rw [← li_log_model_eq hx]
  refine (scaled_log_error hS (liPoly_lower hx) he (by simpa only [mul_comm] using hb)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem twoTerm_budget {n : ℝ} (hn : 7 ≤ n) :
    (4/5) / (Real.sqrt (n-1))^3 < 2 / (Real.sqrt (n+1))^3 := by
  have hL : 0 < n-1 := by linarith
  have hR : 0 < n+1 := by linarith
  have hsL : 0 < Real.sqrt (n-1) := Real.sqrt_pos.2 hL
  have hsR : 0 < Real.sqrt (n+1) := Real.sqrt_pos.2 hR
  have hsqL := Real.sq_sqrt hL.le
  have hsqR := Real.sq_sqrt hR.le
  have hs : Real.sqrt (n+1) ≤ (6/5)*Real.sqrt (n-1) := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (6/5)*Real.sqrt (n-1) by positivity) h
    nlinarith
  have hs3 := pow_le_pow_left₀ hsR.le hs 3
  rw [mul_pow] at hs3
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hh : 0 < (Real.sqrt (n-1))^3 := by positivity
  nlinarith only [hs3, hh]

/-- The entire analytic tail follows from the two-term estimate. -/
theorem strict_log_concave_tail_of_twoTerm {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) (hEst : TwoTermEstimate c) {n : ℕ} (hn : 7 ≤ n) :
    c (n - 1) * c (n + 1) < c n ^ 2 := by
  let L : ℝ → ℝ := fun x => c ⌊x⌋₊
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hcastL : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
  have hcastR : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  have hLL : L ((n : ℝ) - 1) = c (n - 1) := by
    rw [← hcastL]
    simp [L]
  have hLM : L (n : ℝ) = c n := by simp [L]
  have hLR : L ((n : ℝ) + 1) = c (n + 1) := by
    rw [← hcastR]
    simp only [L, Nat.floor_natCast]
  have hcurv : liLogModel ((n : ℝ) + 1) - 2*liLogModel n +
      liLogModel ((n : ℝ) - 1) ≤ -(2 / (Real.sqrt ((n : ℝ) + 1))^3) := by
    apply second_diff_le_neg_of_hasDerivAt2
      (F₁ := liModel₁) (F₂ := liModel₂)
    · intro x hx
      exact (hasDerivAt_liLogModel (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      exact hasDerivAt_liLogModel (by linarith [hx.1])
    · intro x hx
      exact hasDerivAt_liModel₁ (by linarith [hx.1])
    · intro x hx
      simpa only [neg_div] using liModel₂_curvature (by linarith [hx.1]) hx.2.le
  let E : ℝ := (1/5) / (Real.sqrt ((n : ℝ) - 1))^3
  have he (x : ℝ) (hx : (n : ℝ) - 1 ≤ x) : (1/5) / (Real.sqrt x)^3 ≤ E := by
    have hpx : 0 < x := by linarith
    have hpos : 0 < (n : ℝ) - 1 := by linarith
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hx) 3
  have errL : |Real.log (L ((n : ℝ) - 1)) - liLogModel ((n : ℝ) - 1)| ≤ E := by
    rw [hLL, ← hcastL]
    exact (twoTerm_log_error hEst (show 6 ≤ n - 1 by omega)).trans
      (he _ (by rw [hcastL]))
  have errM : |Real.log (L (n : ℝ)) - liLogModel n| ≤ E := by
    rw [hLM]
    exact (twoTerm_log_error hEst (show 6 ≤ n by omega)).trans (he _ (by linarith))
  have errR : |Real.log (L ((n : ℝ) + 1)) - liLogModel ((n : ℝ) + 1)| ≤ E := by
    rw [hLR, ← hcastR]
    exact (twoTerm_log_error hEst (show 6 ≤ n + 1 by omega)).trans
      (he _ (by rw [hcastR]; linarith))
  have hbudget : E + 2*E + E < 2 / (Real.sqrt ((n : ℝ) + 1))^3 := by
    unfold E
    rw [show (1/5) / (Real.sqrt ((n : ℝ) - 1))^3 +
      2 * ((1/5) / (Real.sqrt ((n : ℝ) - 1))^3) + (1/5) / (Real.sqrt ((n : ℝ) - 1))^3 =
      (4/5) / (Real.sqrt ((n : ℝ) - 1))^3 by ring]
    exact twoTerm_budget hnR
  have ht := strict_log_concave_of_approx (F := liLogModel) (c := L) (n := (n : ℝ))
    (by rw [hLL]; exact hc _) (by rw [hLM]; exact hc _) (by rw [hLR]; exact hc _)
    hcurv errL errM errR hbudget
  rwa [hLL, hLM, hLR] at ht

theorem strict_log_concave_of_twoTerm {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) (hEst : TwoTermEstimate c)
    (hsmall : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → c (i - 1) * c (i + 1) < c i ^ 2)
    {n : ℕ} (hn : 1 ≤ n) : c (n - 1) * c (n + 1) < c n ^ 2 := by
  by_cases h : 7 ≤ n
  · exact strict_log_concave_tail_of_twoTerm hc hEst h
  · exact hsmall n hn (by omega)

#print axioms strict_log_concave_tail_of_twoTerm
#print axioms strict_log_concave_of_twoTerm
end JTwoTerm

namespace JTwoTerm

noncomputable def radZ (n : ℕ) : ℝ := 4 * Real.pi * Real.sqrt n

/-- Exact expansion, with I₁ expressed by its Poisson integral and the tail indexed from k=2. -/
def RademacherRepresentation (c : ℕ → ℝ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    c n = (2 * Real.pi / Real.sqrt n) *
      (JBessel.poissonI₁ (radZ n) + ∑' j, JBessel.radTerm (A n) (radZ n) j)

/-- Absolute weighted Kloosterman budget, including summability. -/
def KloostermanBudget (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    Summable (JBessel.radWeight (A n)) ∧ (∑' j, JBessel.radWeight (A n) j) ≤ 50

theorem twoTerm_of_rademacher {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hR : RademacherRepresentation c A) (hA : KloostermanBudget A) :
    TwoTermEstimate c := by
  intro n hn
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  let t : ℝ := Real.sqrt n
  let z : ℝ := radZ n
  let N : ℝ := Real.exp z / Real.sqrt (2*Real.pi*z)
  let T : ℝ := ∑' j, JBessel.radTerm (A n) z j
  have ht : 0 < t := Real.sqrt_pos.2 hn₀
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hπ := Real.pi_pos
  have hzdef : z = 4*Real.pi*t := rfl
  have hz : 0 < z := by rw [hzdef]; positivity
  have hN : 0 < N := by unfold N; positivity
  have hroot : Real.sqrt (2*Real.pi*z) = (2*Real.pi)*Real.sqrt 2*Real.sqrt t := by
    rw [hzdef, show 2*Real.pi*(4*Real.pi*t) = (2*Real.pi)^2*(2*t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hpow (m : ℕ) :
      (n:ℝ) ^ (((m:ℝ)+1/2)/2) = t^m * Real.sqrt t := by
    rw [show ((m:ℝ)+1/2)/2 = (1/2)*((m:ℝ)+1/2) by ring,
      Real.rpow_mul hn₀.le, ← Real.sqrt_eq_rpow, Real.rpow_add ht,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hthree : (n:ℝ) ^ (3/4:ℝ) = t * Real.sqrt t := by
    simpa only [Nat.cast_one, pow_one, show ((1:ℝ)+1/2)/2 = 3/4 by ring] using hpow 1
  have hnine : (n:ℝ) ^ (9/4:ℝ) = t^4 * Real.sqrt t := by
    simpa only [Nat.cast_ofNat, show ((4:ℝ)+1/2)/2 = 9/4 by ring] using hpow 4
  have hscale : liScale n = (2*Real.pi/t)*N := by
    change Real.exp z / (Real.sqrt 2 * (n:ℝ)^(3/4:ℝ)) = _
    dsimp only [N]
    rw [hthree, hroot]
    field_simp
  have hd : liPoly n = 1-3/(8*z)-15/(128*z^2) := by
    change 1 - 3/(32*Real.pi)*t⁻¹ - 15/(2048*Real.pi^2)*t⁻¹^2 = _
    rw [hzdef]
    field_simp
    ring
  have hrep : c n / liScale n = (JBessel.poissonI₁ z + T)/N := by
    rw [hscale]
    have hr : c n = (2*Real.pi/t)*(JBessel.poissonI₁ z + T) := hR n hn
    rw [hr]
    field_simp
  have hm := JBessel.poissonI₁_normalized_error hz
  change |JBessel.poissonI₁ z/N - (1-3/(8*z)-15/(128*z^2))| ≤ _ at hm
  rw [← hd] at hm
  have hm' : |JBessel.poissonI₁ z/N - liPoly n| * t^3 ≤ (36/100000:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    have he : (315/(512*z^3))*t^3 = 315/(512*(4*Real.pi)^3) := by
      rw [hzdef]
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity)).2
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 12 by norm_num)
      (show 12 ≤ 4*Real.pi by linarith [Real.pi_gt_three]) 3
    linarith [show (12:ℝ)^3 = 1728 by norm_num]
  obtain ⟨hS, hsum⟩ := hA n hn
  have hT : |T| ≤ (z/2*Real.exp (z/2))*50 := (JBessel.radTail_bound hz.le hS hsum).2
  have ht' : |T/N| * t^3 ≤ (94/1000:ℝ) := by
    rw [abs_div, abs_of_pos hN]
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hN.le)
      (show 0 ≤ t^3 by positivity)
    refine h.trans ((le_of_eq ?_).trans (JBessel.rad_exponential_constant hnR).le)
    dsimp only [N]
    rw [div_div_eq_mul_div, hroot, hnine]
    have hex : Real.exp (z/2) / Real.exp z = Real.exp (-(2*Real.pi*t)) := by
      rw [← Real.exp_sub]
      congr 1
      rw [hzdef]
      ring
    rw [← hex]
    rw [hzdef]
    field_simp
    ring
  have htot : |(JBessel.poissonI₁ z+T)/N-liPoly n| * t^3 ≤ (95/1000:ℝ) := by
    rw [add_div, show JBessel.poissonI₁ z/N + T/N - liPoly n =
      (JBessel.poissonI₁ z/N-liPoly n) + T/N by ring]
    have hb := mul_le_mul_of_nonneg_right (abs_add_le (JBessel.poissonI₁ z/N-liPoly n) (T/N))
      (show 0 ≤ t^3 by positivity)
    nlinarith only [hb, hm', ht']
  rw [hrep]
  exact (le_div_iff₀ (show 0 < t^3 by positivity)).2 htot

#print axioms twoTerm_of_rademacher
end JTwoTerm


namespace OMA.S_oeis_a000521
open PowerSeries
local notation "PS" => PowerSeries ℤ

private def jetAt (v : List ℤ) (i : ℕ) : ℤ := (v[i]?).getD 0
private def Conv (v w z : List ℤ) : Prop :=
  ∀ i : Fin 9, (∑ p ∈ Finset.antidiagonal i.val, jetAt v p.1 * jetAt w p.2) = jetAt z i.val
private noncomputable def js (v : List ℤ) : PS := PowerSeries.mk (jetAt v)

private theorem jet_mul {f g : PS} {v w z : List ℤ}
    (hf : Agree 8 f (js v)) (hg : Agree 8 g (js w)) (h : Conv v w z) :
    Agree 8 (f*g) (js z) := by
  intro i hi
  rw [agree_mul hf hg i hi, coeff_mul]
  simpa only [js, coeff_mk] using h ⟨i, by omega⟩

private theorem jet_rfl (v : List ℤ) : Agree 8 (js v) (js v) := fun _ _ => rfl

private theorem jet_pow24 {f : PS} {v v2 v4 v8 v16 vz : List ℤ}
    (h : Agree 8 f (js v)) (c2 : Conv v v v2) (c4 : Conv v2 v2 v4)
    (c8 : Conv v4 v4 v8) (c16 : Conv v8 v8 v16) (cz : Conv v16 v8 vz) :
    Agree 8 (f^24) (js vz) := by
  have h2 : Agree 8 (f^2) (js v2) := by simpa only [pow_two] using jet_mul h h c2
  have h4 : Agree 8 (f^4) (js v4) := by
    rw [show (4:ℕ)=2+2 by decide, pow_add]
    exact jet_mul h2 h2 c4
  have h8 : Agree 8 (f^8) (js v8) := by
    rw [show (8:ℕ)=4+4 by decide, pow_add]
    exact jet_mul h4 h4 c8
  have h16 : Agree 8 (f^16) (js v16) := by
    rw [show (16:ℕ)=8+8 by decide, pow_add]
    exact jet_mul h8 h8 c16
  rw [show (24:ℕ)=16+8 by decide, pow_add]
  exact jet_mul h16 h8 cz

private theorem fac_jet (k : ℕ) {v : List ℤ}
    (h : ∀ i : Fin 9, (if i.val = 0 then (1:ℤ) else 0) -
        (if i.val = k+1 then 1 else 0) = jetAt v i.val) :
    Agree 8 (fac k) (js v) := by
  intro i hi
  rw [fac, map_sub, coeff_one, coeff_X_pow, js, coeff_mk]
  exact h ⟨i, by omega⟩

private theorem e_jet {v : List ℤ}
    (h : ∀ i : Fin 9, (if i.val = 0 then (1:ℤ) else
       240 * (ArithmeticFunction.sigma 3 i.val : ℤ)) = jetAt v i.val) :
    Agree 8 E4 (js v) := by
  intro i hi
  simpa only [E4, js, coeff_mk] using h ⟨i, by omega⟩

private theorem one_jet : Agree 8 (1 : PS) (js [1,0,0,0,0,0,0,0,0]) := by
  intro i hi
  rw [coeff_one, js, coeff_mk]
  interval_cases i <;> decide

private theorem Agree.trans8 {f g h : PS} (h1 : Agree 8 f g) (h2 : Agree 8 g h) :
    Agree 8 f h := fun _ hi => (h1 _ hi).trans (h2 _ hi)

private theorem Agree.symm8 {f g : PS} (h : Agree 8 f g) : Agree 8 g f :=
  fun _ hi => (h _ hi).symm

private theorem fac0_verified : Agree 8 ((fac 0)^24) (js [1,-24,276,-2024,10626,-42504,134596,-346104,735471]) := by
  refine jet_pow24 (v := [1,-1,0,0,0,0,0,0,0]) (v2 := [1,-2,1,0,0,0,0,0,0]) (v4 := [1,-4,6,-4,1,0,0,0,0])
    (v8 := [1,-8,28,-56,70,-56,28,-8,1]) (v16 := [1,-16,120,-560,1820,-4368,8008,-11440,12870]) (fac_jet 0 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den1_verified :
    Agree 8 (∏ i ∈ Finset.range 1, fac i ^ 24) (js [1,-24,276,-2024,10626,-42504,134596,-346104,735471]) := by
  rw [show (1:ℕ) = 0+1 by decide, Finset.prod_range_succ]
  rw [Finset.prod_range_zero]
  exact jet_mul one_jet fac0_verified (by unfold Conv; decide +kernel)

private theorem fac1_verified : Agree 8 ((fac 1)^24) (js [1,0,-24,0,276,0,-2024,0,10626]) := by
  refine jet_pow24 (v := [1,0,-1,0,0,0,0,0,0]) (v2 := [1,0,-2,0,1,0,0,0,0]) (v4 := [1,0,-4,0,6,0,-4,0,1])
    (v8 := [1,0,-8,0,28,0,-56,0,70]) (v16 := [1,0,-16,0,120,0,-560,0,1820]) (fac_jet 1 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den2_verified :
    Agree 8 (∏ i ∈ Finset.range 2, fac i ^ 24) (js [1,-24,252,-1448,4278,-552,-46276,163944,-110055]) := by
  rw [show (2:ℕ) = 1+1 by decide, Finset.prod_range_succ]
  exact jet_mul den1_verified fac1_verified (by unfold Conv; decide +kernel)

private theorem fac2_verified : Agree 8 ((fac 2)^24) (js [1,0,0,-24,0,0,276,0,0]) := by
  refine jet_pow24 (v := [1,0,0,-1,0,0,0,0,0]) (v2 := [1,0,0,-2,0,0,1,0,0]) (v4 := [1,0,0,-4,0,0,6,0,0])
    (v8 := [1,0,0,-8,0,0,28,0,0]) (v16 := [1,0,0,-16,0,0,120,0,0]) (fac_jet 2 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den3_verified :
    Agree 8 (∏ i ∈ Finset.range 3, fac i ^ 24) (js [1,-24,252,-1472,4854,-6600,-11248,54648,-27255]) := by
  rw [show (3:ℕ) = 2+1 by decide, Finset.prod_range_succ]
  exact jet_mul den2_verified fac2_verified (by unfold Conv; decide +kernel)

private theorem fac3_verified : Agree 8 ((fac 3)^24) (js [1,0,0,0,-24,0,0,0,276]) := by
  refine jet_pow24 (v := [1,0,0,0,-1,0,0,0,0]) (v2 := [1,0,0,0,-2,0,0,0,1]) (v4 := [1,0,0,0,-4,0,0,0,6])
    (v8 := [1,0,0,0,-8,0,0,0,28]) (v16 := [1,0,0,0,-16,0,0,0,120]) (fac_jet 3 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den4_verified :
    Agree 8 (∏ i ∈ Finset.range 4, fac i ^ 24) (js [1,-24,252,-1472,4830,-6024,-17296,89976,-143475]) := by
  rw [show (4:ℕ) = 3+1 by decide, Finset.prod_range_succ]
  exact jet_mul den3_verified fac3_verified (by unfold Conv; decide +kernel)

private theorem fac4_verified : Agree 8 ((fac 4)^24) (js [1,0,0,0,0,-24,0,0,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,-1,0,0,0]) (v2 := [1,0,0,0,0,-2,0,0,0]) (v4 := [1,0,0,0,0,-4,0,0,0])
    (v8 := [1,0,0,0,0,-8,0,0,0]) (v16 := [1,0,0,0,0,-16,0,0,0]) (fac_jet 4 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den5_verified :
    Agree 8 (∏ i ∈ Finset.range 5, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16720,83928,-108147]) := by
  rw [show (5:ℕ) = 4+1 by decide, Finset.prod_range_succ]
  exact jet_mul den4_verified fac4_verified (by unfold Conv; decide +kernel)

private theorem fac5_verified : Agree 8 ((fac 5)^24) (js [1,0,0,0,0,0,-24,0,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,-1,0,0]) (v2 := [1,0,0,0,0,0,-2,0,0]) (v4 := [1,0,0,0,0,0,-4,0,0])
    (v8 := [1,0,0,0,0,0,-8,0,0]) (v16 := [1,0,0,0,0,0,-16,0,0]) (fac_jet 5 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den6_verified :
    Agree 8 (∏ i ∈ Finset.range 6, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84504,-114195]) := by
  rw [show (6:ℕ) = 5+1 by decide, Finset.prod_range_succ]
  exact jet_mul den5_verified fac5_verified (by unfold Conv; decide +kernel)

private theorem fac6_verified : Agree 8 ((fac 6)^24) (js [1,0,0,0,0,0,0,-24,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,0,-1,0]) (v2 := [1,0,0,0,0,0,0,-2,0]) (v4 := [1,0,0,0,0,0,0,-4,0])
    (v8 := [1,0,0,0,0,0,0,-8,0]) (v16 := [1,0,0,0,0,0,0,-16,0]) (fac_jet 6 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den7_verified :
    Agree 8 (∏ i ∈ Finset.range 7, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113619]) := by
  rw [show (7:ℕ) = 6+1 by decide, Finset.prod_range_succ]
  exact jet_mul den6_verified fac6_verified (by unfold Conv; decide +kernel)

private theorem fac7_verified : Agree 8 ((fac 7)^24) (js [1,0,0,0,0,0,0,0,-24]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,0,0,-1]) (v2 := [1,0,0,0,0,0,0,0,-2]) (v4 := [1,0,0,0,0,0,0,0,-4])
    (v8 := [1,0,0,0,0,0,0,0,-8]) (v16 := [1,0,0,0,0,0,0,0,-16]) (fac_jet 7 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den8_verified :
    Agree 8 (∏ i ∈ Finset.range 8, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113643]) := by
  rw [show (8:ℕ) = 7+1 by decide, Finset.prod_range_succ]
  exact jet_mul den7_verified fac7_verified (by unfold Conv; decide +kernel)


private theorem E_verified : Agree 8 E4 (js [1,240,2160,6720,17520,30240,60480,82560,140400]) :=
  e_jet (by decide +kernel)
private theorem E_sq_verified : Agree 8 (E4*E4) (js [1,480,61920,1050240,7926240,37500480,135480960,395301120,1014559200]) :=
  jet_mul E_verified E_verified (by unfold Conv; decide +kernel)
private theorem E_cube_verified : Agree 8 (E4^3) (js [1,720,179280,16954560,396974160,4632858720,34413301440,187477879680,814940600400]) := by
  rw [show (3:ℕ)=2+1 by decide, pow_succ, pow_two]
  exact jet_mul E_sq_verified E_verified (by unfold Conv; decide +kernel)

private def expected : List ℤ := [1,744,196884,21493760,864299970,20245856256,333202640600,4252023300096,44656994071935]

private theorem qj_jet_verified : Agree 8 qj (js expected) := by
  have hD : Agree 8 D (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113643]) :=
    (def_den_agree 8).trans8 den8_verified
  have h : Agree 8 (js expected * D) (E4^3) := by
    apply (jet_mul (jet_rfl expected) hD ?_).trans8 E_cube_verified.symm8
    unfold Conv expected
    decide +kernel
  have he := agree_mul h (show Agree 8 (invOfUnit D 1) (invOfUnit D 1) from fun _ _ => rfl)
  rw [mul_assoc, mul_invOfUnit _ _ (by simpa using ccD_pos), mul_one] at he
  exact he.symm8

theorem first_eight_j_coefficients (i : ℕ) (hi : i ≤ 7) :
    a i = jetAt expected (i+1) := by
  unfold a
  simpa only [js, coeff_mk] using qj_jet_verified (i+1) (by omega)

theorem a_log_concave_initial (i : ℕ) (hi : 1 ≤ i) (h6 : i ≤ 6) :
    a (i - 1) * a (i + 1) < a i ^ 2 := by
  rw [first_eight_j_coefficients (i-1) (by omega),
    first_eight_j_coefficients (i+1) (by omega), first_eight_j_coefficients i (by omega)]
  interval_cases i <;> decide +kernel

#print axioms first_eight_j_coefficients
#print axioms a_log_concave_initial
end OMA.S_oeis_a000521


namespace OMA.S_oeis_a000521

theorem a_strict_log_concave_of_rademacher {A : ℕ → ℕ → ℝ}
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ)) A)
    (hA : JTwoTerm.KloostermanBudget A) {n : ℕ} (hn : 1 ≤ n) :
    a (n - 1) * a (n + 1) < a n ^ 2 := by
  exact_mod_cast (JTwoTerm.strict_log_concave_of_twoTerm
    (c := fun i => (a i : ℝ)) (fun i => by exact_mod_cast a_positive i)
    (JTwoTerm.twoTerm_of_rademacher hR hA)
    (fun i hi h6 => by exact_mod_cast a_log_concave_initial i hi h6) hn)

theorem a_ratio_strict_decreasing_of_rademacher {A : ℕ → ℕ → ℝ}
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ)) A)
    (hA : JTwoTerm.KloostermanBudget A) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  have hp (i : ℕ) : 0 < (a i : ℚ) := by exact_mod_cast a_positive i
  apply (div_lt_div_iff₀ (hp _) (hp _)).2
  have h := a_strict_log_concave_of_rademacher hR hA (n := n+1) (by omega)
  rw [show n+1-1 = n by omega] at h
  exact_mod_cast (show a (n+2) * a n < a (n+1)*a (n+1) by
    simpa only [pow_two, mul_comm] using h)

#check a_strict_log_concave_of_rademacher
#print axioms a_strict_log_concave_of_rademacher
#print axioms a_ratio_strict_decreasing_of_rademacher
end OMA.S_oeis_a000521




set_option maxHeartbeats 1500000

open Finset MeasureTheory Set

namespace JDivisor

noncomputable def w (n : ℕ) : ℝ := (n:ℝ) ^ (-5/4:ℝ)
noncomputable def v (n : ℕ) : ℝ := (n.divisors.card : ℝ) * w n

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity
private theorem v_nonneg (n : ℕ) : 0 ≤ v n := mul_nonneg (Nat.cast_nonneg _) (w_nonneg _)

private theorem quarter_pow4 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4:ℝ))^4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem telescoping_bound {x : ℝ} (hx : 0 < x) :
    (x+1) ^ (-5/4:ℝ) ≤ 4 * (x^(-1/4:ℝ) - (x+1)^(-1/4:ℝ)) := by
  let a := x^(1/4:ℝ)
  let b := (x+1)^(1/4:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hx1 : 0 < x+1 := by linarith
  have hb : 0 < b := Real.rpow_pos_of_pos hx1 _
  have hab : a ≤ b := Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
  have h4a : a^4 = x := quarter_pow4 hx.le
  have h4b : b^4 = x+1 := quarter_pow4 hx1.le
  let P := b^3+b^2*a+b*a^2+a^3
  have hP : P ≤ 4*b^3 := by
    have ha3 : a^3 ≤ b^3 := pow_le_pow_left₀ ha.le hab 3
    have ha2 : a^2 ≤ b^2 := pow_le_pow_left₀ ha.le hab 2
    have h1 := mul_le_mul_of_nonneg_left hab (sq_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left ha2 hb.le
    dsimp [P]
    nlinarith only [ha3, h1, h2]
  have hid : (b-a)*P = 1 := by
    calc
      _ = b^4-a^4 := by dsimp [P]; ring
      _ = 1 := by rw [h4a,h4b]; ring
  have habP : a*b*P ≤ 4*b^5 := by
    calc
      _ ≤ a*b*(4*b^3) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ b*b*(4*b^3) := by gcongr
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_left habP (sub_nonneg.mpr hab)
  have hgoal : a*b ≤ 4*(b-a)*b^5 := by
    calc
      _ = (b-a)*(a*b*P) := by
        rw [show (b-a)*(a*b*P) = a*b*((b-a)*P) by ring, hid, mul_one]
      _ ≤ (b-a)*(4*b^5) := hprod
      _ = _ := by ring
  have hb5 : (x+1)^(-5/4:ℝ) = 1/b^5 := by
    rw [show (-5/4:ℝ) = -(1/4*((5:ℕ):ℝ)) by norm_num,
      Real.rpow_neg hx1.le, Real.rpow_mul_natCast hx1.le]
    simp [b, one_div]
  have han : x^(-1/4:ℝ) = a⁻¹ := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hx.le]
  have hbn : (x+1)^(-1/4:ℝ) = b⁻¹ := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hx1.le]
  rw [hb5, han, hbn]
  have he : 4*(a⁻¹-b⁻¹) = (4*(b-a))/(a*b) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul] using hgoal

private theorem w_tail_partial (N : ℕ) :
    (∑ j ∈ Finset.range N, w (j+2)) ≤ 4*(1-((N:ℝ)+1)^(-1/4:ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := telescoping_bound (x := (N:ℝ)+1) (by positivity)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    unfold w
    rw [Nat.cast_add, Nat.cast_ofNat]
    have he : (N:ℝ)+2 = (N:ℝ)+1+1 := by ring
    rw [he]
    change (∑ j ∈ Finset.range N, w (j+2)) + ((N:ℝ)+1+1)^(-5/4:ℝ) ≤ _
    linarith only [ih,h]

theorem w_sum : Summable w ∧ (∑' n, w n) ≤ 5 := by
  have htail (N : ℕ) : (∑ j ∈ Finset.range N, w (j+2)) ≤ 4 := by
    have h := w_tail_partial N
    have hp : 0 ≤ ((N:ℝ)+1)^(-1/4:ℝ) := by positivity
    linarith
  have hs : Summable (fun j => w (j+2)) := summable_of_sum_range_le (fun _ => w_nonneg _) htail
  have ht := hs.tsum_le_of_sum_range_le htail
  have hsw : Summable w := (summable_nat_add_iff 2).1 hs
  have hadd := hsw.sum_add_tsum_nat_add 2
  have h0 : w 0 = 0 := by norm_num [w, Real.zero_rpow]
  have h1 : w 1 = 1 := by norm_num [w]
  rw [show (∑ i ∈ Finset.range 2, w i) = 1 by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, zero_add]] at hadd
  exact ⟨hsw, by linarith⟩

private theorem v_as_sum (n : ℕ) :
    v n = ∑ p ∈ n.divisorsAntidiagonal, w p.1 * w p.2 := by
  classical
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, w n := by
      rw [Finset.sum_const, nsmul_eq_mul, hc, v]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hh := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [← hh]
      simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem tau_partial (N : ℕ) : (∑ n ∈ Finset.range N, v n) ≤ 25 := by
  classical
  let R := Finset.range N
  let U := R.biUnion Nat.divisorsAntidiagonal
  have hdis : Set.PairwiseDisjoint (↑R : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hab ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1)
  have hsub : U ⊆ R ×ˢ R := by
    intro p hp
    obtain ⟨n, hn, hm⟩ := Finset.mem_biUnion.mp hp
    have hh := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have hn' : n < N := Finset.mem_range.mp hn
    have hL : p.1 ≤ n := by
      rw [← hh]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hm))
    have hR : p.2 ≤ n := by
      rw [← hh, mul_comm]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hm))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hL.trans_lt hn'),
      Finset.mem_range.mpr (hR.trans_lt hn')⟩
  have hw : (∑ i ∈ R, w i) ≤ 5 :=
    (w_sum.1.sum_le_tsum R (fun i _ => w_nonneg i)).trans w_sum.2
  have hw0 : 0 ≤ ∑ i ∈ R, w i := Finset.sum_nonneg fun i _ => w_nonneg i
  calc
    (∑ n ∈ R, v n) = ∑ p ∈ U, w p.1 * w p.2 := by
      simp only [v_as_sum, U, Finset.sum_biUnion hdis]
    _ ≤ ∑ p ∈ R ×ˢ R, w p.1 * w p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (w_nonneg _) (w_nonneg _))
    _ = (∑ i ∈ R, w i)^2 := by
      rw [Finset.sum_product, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_self_le_mul_self hw0 hw]

theorem tau_tail : Summable (fun j => v (j+2)) ∧ (∑' j, v (j+2)) ≤ 24 := by
  have hs : Summable v := summable_of_sum_range_le v_nonneg tau_partial
  have hT : (∑' n, v n) ≤ 25 := Real.tsum_le_of_sum_range_le v_nonneg tau_partial
  have hadd := hs.sum_add_tsum_nat_add 2
  have h0 : v 0 = 0 := by norm_num [v, w]
  have h1 : v 1 = 1 := by norm_num [v, w]
  rw [show (∑ i ∈ Finset.range 2, v i) = 1 by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, zero_add]] at hadd
  exact ⟨(summable_nat_add_iff 2).2 hs, by linarith⟩

theorem weighted_budget {A : ℕ → ℝ}
    (hA : ∀ k : ℕ, 2 ≤ k → |A k| ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)) :
    Summable (fun j : ℕ => |A (j+2)|/((j:ℝ)+2)^2) ∧
      (∑' j : ℕ, |A (j+2)|/((j:ℝ)+2)^2) ≤ 48 := by
  have hDom (j : ℕ) : |A (j+2)|/((j:ℝ)+2)^2 ≤ 2*v (j+2) := by
    have hk : (0:ℝ) < ((j+2:ℕ):ℝ) := by positivity
    rw [← show ((j+2:ℕ):ℝ) = (j:ℝ)+2 by norm_num]
    refine (div_le_div_of_nonneg_right (hA _ (by omega)) (by positivity)).trans_eq ?_
    unfold v w
    rw [show (-5/4:ℝ) = 3/4 - ((2:ℕ):ℝ) by norm_num, Real.rpow_sub_natCast hk.ne']
    ring
  have hS : Summable (fun j => 2*v (j+2)) := tau_tail.1.mul_left _
  have hs := Summable.of_nonneg_of_le (fun j => by positivity) hDom hS
  refine ⟨hs, (hs.tsum_le_tsum hDom hS).trans ?_⟩
  rw [tsum_mul_left]
  linarith [tau_tail.2]

#print axioms telescoping_bound
#print axioms tau_tail
#print axioms weighted_budget
end JDivisor






namespace JKloosterman

abbrev NZ (K : Type*) [Zero K] := {x : K // x ≠ 0}
abbrev Pair (K : Type*) [Zero K] := NZ K × NZ K
abbrev Quad (K : Type*) [Zero K] := Pair K × Pair K

def pairSum {K : Type*} [Field K] (x : Pair K) : K := x.1.val + x.2.val
def pairInvSum {K : Type*} [Field K] (x : Pair K) : K := x.1.val⁻¹ + x.2.val⁻¹

private theorem invsum {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ + b⁻¹ = (a+b)/(a*b) := by
  field_simp
  ring

private theorem pair_prod_of_sums {K : Type*} [Field K] {x y : Pair K}
    (hs : pairSum x = pairSum y) (hi : pairInvSum x = pairInvSum y)
    (h0 : pairSum x ≠ 0) :
    x.1.val * x.2.val = y.1.val * y.2.val := by
  unfold pairInvSum at hi
  rw [invsum x.1.property x.2.property, invsum y.1.property y.2.property] at hi
  change pairSum x / (x.1.val*x.2.val) = pairSum y / (y.1.val*y.2.val) at hi
  rw [← hs] at hi
  have hh := (div_eq_div_iff (mul_ne_zero x.1.property x.2.property)
    (mul_ne_zero y.1.property y.2.property)).mp hi
  exact (mul_left_cancel₀ h0 hh).symm

theorem pair_eq_or_swap {K : Type*} [Field K] {x y : Pair K}
    (hs : pairSum x = pairSum y) (hi : pairInvSum x = pairInvSum y)
    (h0 : pairSum x ≠ 0) : y = x ∨ y = x.swap := by
  have hp := pair_prod_of_sums hs hi h0
  have hh : (y.1.val-x.1.val)*(y.1.val-x.2.val) = 0 := by
    have hc := congrArg (fun z : K => y.1.val*z) hs
    unfold pairSum at hc
    linear_combination hp - hc
  rcases mul_eq_zero.mp hh with h|h
  · left
    have h1 := sub_eq_zero.mp h
    have h2 : y.2.val = x.2.val := by
      unfold pairSum at hs
      rw [h1] at hs
      exact (add_left_cancel hs).symm
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · right
    have h1 := sub_eq_zero.mp h
    have h2 : y.2.val = x.1.val := by
      unfold pairSum at hs
      rw [h1, add_comm x.1.val x.2.val] at hs
      exact (add_left_cancel hs).symm
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

noncomputable def solutions (K : Type*) [Field K] [Fintype K] : Finset (Quad K) := by
  classical
  exact Finset.univ.filter fun q => pairSum q.1 = pairSum q.2 ∧ pairInvSum q.1 = pairInvSum q.2

private def zeroPair {K : Type*} [Field K] (x : NZ K) : Pair K :=
  (x, ⟨-x.val, neg_ne_zero.mpr x.property⟩)

private theorem eq_zeroPair {K : Type*} [Field K] {x : Pair K}
    (hx : pairSum x = 0) : x = zeroPair x.1 := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact eq_neg_of_add_eq_zero_right hx

/-- The nonzero-sum fibers lie in two graphs, and the zero-sum fiber contributes a square. -/
theorem solutions_card_le_sub_one (K : Type*) [Field K] [Fintype K] :
    (solutions K).card ≤ 3 * (Fintype.card K - 1)^2 := by
  classical
  let Z : Finset (Pair K) := Finset.univ.image zeroPair
  let U : Finset (Pair K) := Finset.univ
  let D : Finset (Quad K) := U.image fun x => (x,x)
  let W : Finset (Quad K) := U.image fun x => (x,x.swap)
  have hsub : solutions K ⊆ (Z ×ˢ Z) ∪ (D ∪ W) := by
    rintro ⟨x,y⟩ h
    have hh := (Finset.mem_filter.mp h).2
    rcases hh with ⟨hs,hi⟩
    change pairSum x = pairSum y at hs
    change pairInvSum x = pairInvSum y at hi
    by_cases hz : pairSum x = 0
    · have hzy : pairSum y = 0 := hs.symm.trans hz
      have hZx : x ∈ Z := Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, (eq_zeroPair hz).symm⟩
      have hZy : y ∈ Z := Finset.mem_image.mpr ⟨y.1, Finset.mem_univ _, (eq_zeroPair hzy).symm⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr ⟨hZx,hZy⟩))
    · rcases pair_eq_or_swap hs hi hz with h'|h'
      · subst y
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))))
      · subst y
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))))
  have hNZeq : Fintype.card (NZ K) = Fintype.card K - 1 := by
    change Fintype.card {x : K // ¬ x = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hNZ := hNZeq.le
  have hZ : Z.card ≤ Fintype.card K - 1 :=
    (Finset.card_image_le.trans_eq Finset.card_univ).trans hNZ
  have hU : U.card ≤ (Fintype.card K - 1)^2 := by
    dsimp [U]
    rw [Fintype.card_prod, pow_two]
    exact Nat.mul_le_mul hNZ hNZ
  have hD : D.card ≤ (Fintype.card K - 1)^2 :=
    Finset.card_image_le.trans hU
  have hW : W.card ≤ (Fintype.card K - 1)^2 :=
    Finset.card_image_le.trans hU
  have hZZ : (Z ×ˢ Z).card ≤ (Fintype.card K - 1)^2 := by
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul hZ hZ
  calc
    _ ≤ ((Z ×ˢ Z) ∪ (D ∪ W)).card := Finset.card_le_card hsub
    _ ≤ (Z ×ˢ Z).card + (D ∪ W).card := Finset.card_union_le _ _
    _ ≤ (Z ×ˢ Z).card + (D.card+W.card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ _ := by omega

theorem solutions_card_le (K : Type*) [Field K] [Fintype K] :
    (solutions K).card ≤ 3 * (Fintype.card K)^2 := by
  refine (solutions_card_le_sub_one K).trans ?_
  gcongr
  exact Nat.sub_le _ _

theorem zmod_solutions_card_le (p : ℕ) [Fact (Nat.Prime p)] [NeZero p] :
    (solutions (ZMod p)).card ≤ 3*p^2 := by
  simpa only [ZMod.card] using solutions_card_le (ZMod p)

#print axioms pair_eq_or_swap
#print axioms solutions_card_le_sub_one
#print axioms solutions_card_le
#print axioms zmod_solutions_card_le
end JKloosterman



open Finset

namespace JKloosterman

noncomputable def kloosterman {m : ℕ} [NeZero m] (a b : ZMod m) : ℂ :=
  ∑ x : (ZMod m)ˣ, ZMod.stdAddChar (a*(x:ZMod m) + b*((x⁻¹ : (ZMod m)ˣ):ZMod m))

theorem stdChar_orthogonality {m : ℕ} [NeZero m] (t : ZMod m) :
    (∑ i : ZMod m, ZMod.stdAddChar (t*i)) = if t=0 then (m:ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

theorem kloosterman_scale {m : ℕ} [NeZero m] (a b : ZMod m) (t : (ZMod m)ˣ) :
    kloosterman a b = kloosterman (a*(t:ZMod m)) (b*((t⁻¹ : (ZMod m)ˣ):ZMod m)) := by
  classical
  unfold kloosterman
  let f : (ZMod m)ˣ → ℂ := fun x =>
    ZMod.stdAddChar (a*(x:ZMod m) + b*((x⁻¹ : (ZMod m)ˣ):ZMod m))
  calc
    _ = ∑ x : (ZMod m)ˣ, f (t*x) := (Equiv.sum_comp (Equiv.mulLeft t) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      unfold f
      simp only [Units.val_mul, mul_inv_rev]
      congr 1
      ring

noncomputable def orbitMap {p : ℕ} [NeZero p] (a b : ZMod p)
    (t : (ZMod p)ˣ) : ZMod p × ZMod p :=
  (a*(t:ZMod p), b*((t⁻¹ : (ZMod p)ˣ):ZMod p))

theorem orbitMap_injective {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (a b : ZMod p) (ha : a ≠ 0) : Function.Injective (orbitMap a b) := by
  intro t u h
  apply Units.ext
  exact mul_left_cancel₀ ha (congrArg Prod.fst h)

theorem orbit_fourth_le {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (a b : ZMod p) (ha : a ≠ 0) :
    ((p:ℝ)-1)*‖kloosterman a b‖^4 ≤
      ∑ x : ZMod p, ∑ y : ZMod p, ‖kloosterman x y‖^4 := by
  classical
  let U : Finset ((ZMod p)ˣ) := Finset.univ
  let M := U.image (orbitMap a b)
  let W : ZMod p × ZMod p → ℝ := fun q => ‖kloosterman q.1 q.2‖^4
  have he : (∑ t ∈ M, W t) = ((p:ℝ)-1)*‖kloosterman a b‖^4 := by
    unfold M
    rw [Finset.sum_image (orbitMap_injective a b ha).injOn]
    have hW (t : (ZMod p)ˣ) : W (orbitMap a b t) = ‖kloosterman a b‖^4 := by
      unfold W orbitMap
      rw [← kloosterman_scale a b t]
    simp only [hW, U, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_units, ZMod.card]
    have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
    rw [Nat.cast_sub hp, Nat.cast_one]
  rw [← he]
  calc
    _ ≤ ∑ t : ZMod p × ZMod p, W t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by unfold W; positivity)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product]

#print axioms stdChar_orthogonality
#print axioms kloosterman_scale
#print axioms orbit_fourth_le
end JKloosterman

namespace JKloosterman
open scoped Classical

private theorem stdChar_conj {m : ℕ} [NeZero m] (t : ZMod m) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle t)).symm.trans (Circle.coe_inv _)

private noncomputable def phase {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (a b : ZMod p) (x : Pair (ZMod p)) : ZMod p :=
  a*pairSum x + b*pairInvSum x

private theorem kloosterman_nz {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (a b : ZMod p) :
    kloosterman a b = ∑ x : NZ (ZMod p), ZMod.stdAddChar (a*x.val + b*x.val⁻¹) := by
  unfold kloosterman
  have he := Equiv.sum_comp (unitsEquivNeZero : (ZMod p)ˣ ≃ NZ (ZMod p))
    (fun x => ZMod.stdAddChar (a*x.val + b*x.val⁻¹))
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro x _
  rw [Units.val_inv_eq_inv_val]
  rfl

private theorem square_as_pairs {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (a b : ZMod p) :
    kloosterman a b ^ 2 = ∑ x : Pair (ZMod p), ZMod.stdAddChar (phase a b x) := by
  rw [kloosterman_nz, pow_two, Finset.sum_mul, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [phase,pairSum,pairInvSum]
  ring

private theorem fourth_as_quads {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (a b : ZMod p) :
    ((‖kloosterman a b‖^4:ℝ):ℂ) =
      ∑ x : Quad (ZMod p), ZMod.stdAddChar (phase a b x.1 - phase a b x.2) := by
  let S := kloosterman a b
  have hh : ((‖S‖^4:ℝ):ℂ) = S^2 * star (S^2) := by
    have hc : S * star S = (‖S‖^2:ℝ) := by
      change S * (starRingEnd ℂ) S = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      _ = ((‖S‖^2:ℝ):ℂ)^2 := by push_cast; ring
      _ = (S*star S)^2 := by rw [hc]
      _ = _ := by rw [mul_pow, star_pow]
  change ((‖S‖^4:ℝ):ℂ) = _
  rw [hh]
  dsimp only [S]
  rw [square_as_pairs, star_sum, Finset.sum_mul]
  have hU : (Finset.univ : Finset (Quad (ZMod p))) =
      (Finset.univ : Finset (Pair (ZMod p))) ×ˢ (Finset.univ : Finset (Pair (ZMod p))) :=
    Finset.univ_product_univ.symm
  rw [hU, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [stdChar_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

private theorem orthogonal_pair {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (q : Quad (ZMod p)) :
    (∑ a : ZMod p, ∑ b : ZMod p, ZMod.stdAddChar (phase a b q.1 - phase a b q.2)) =
      if pairSum q.1 = pairSum q.2 ∧ pairInvSum q.1 = pairInvSum q.2 then (p:ℂ)^2 else 0 := by
  have h (a b : ZMod p) : phase a b q.1 - phase a b q.2 =
      (pairSum q.1 - pairSum q.2)*a + (pairInvSum q.1-pairInvSum q.2)*b := by
    unfold phase; ring
  simp_rw [h, AddChar.map_add_eq_mul, ← Finset.mul_sum, stdChar_orthogonality]
  rw [← Finset.sum_mul, stdChar_orthogonality]
  by_cases h₁ : pairSum q.1 = pairSum q.2 <;>
    by_cases h₂ : pairInvSum q.1 = pairInvSum q.2 <;>
    simp [sub_eq_zero,h₁,h₂,pow_two]

theorem fourth_moment {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] :
    (∑ a : ZMod p, ∑ b : ZMod p, ‖kloosterman a b‖^4) =
      (p:ℝ)^2 * ((solutions (ZMod p)).card:ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [fourth_as_quads]
  have hm (F : ZMod p → ZMod p → Quad (ZMod p) → ℂ) :
      (∑ a, ∑ b, ∑ q, F a b q) = ∑ q, ∑ a, ∑ b, F a b q := by
    calc
      _ = ∑ a, ∑ q, ∑ b, F a b q := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hm]
  simp_rw [orthogonal_pair]
  rw [← Finset.sum_filter]
  have hF : (Finset.univ.filter fun q : Quad (ZMod p) =>
      pairSum q.1 = pairSum q.2 ∧ pairInvSum q.1 = pairInvSum q.2) = solutions (ZMod p) := by
    ext q
    simp [solutions]
  rw [hF]
  simp [mul_comm, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]

theorem prime_bound {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (a b : ZMod p) (ha : a ≠ 0) :
    ‖kloosterman a b‖ ≤ 2*(p:ℝ)^(3/4:ℝ) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hcard := solutions_card_le_sub_one (ZMod p)
  rw [ZMod.card] at hcard
  have hcr : ((solutions (ZMod p)).card : ℝ) ≤ 3*((p:ℝ)-1)^2 := by
    have hh := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast [Nat.cast_sub (Fact.out : Nat.Prime p).one_le] at hh
    exact hh
  have h := orbit_fourth_le a b ha
  rw [fourth_moment] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hcr (sq_nonneg _))
  have hk : 0 < (p:ℝ)-1 := by linarith
  have hu : ‖kloosterman a b‖^4 ≤ 3*(p:ℝ)^2*((p:ℝ)-1) := by
    apply (le_of_mul_le_mul_left ?_ hk)
    nlinarith only [h']
  have hv : ‖kloosterman a b‖^4 ≤ 16*(p:ℝ)^3 := by
    apply hu.trans
    nlinarith [sq_nonneg (p:ℝ), mul_nonneg (sq_nonneg (p:ℝ)) hp₀.le]
  have hr : ((p:ℝ)^(3/4:ℝ))^4 = (p:ℝ)^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀.le]
    norm_num
  have hpow : ‖kloosterman a b‖^4 ≤ (2*(p:ℝ)^(3/4:ℝ))^4 := by
    rw [mul_pow, hr]
    norm_num
    exact hv
  by_contra! hbad
  have hlt := pow_lt_pow_left₀ hbad (show 0 ≤ 2*(p:ℝ)^(3/4:ℝ) by positivity) (by decide : (4:ℕ) ≠ 0)
  exact (not_lt_of_ge hpow) hlt

#print axioms fourth_moment
#print axioms prime_bound
end JKloosterman
namespace JKloosterman

private theorem not_dvd_two {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ¬ (p : ℤ) ∣ (2 : ℤ) := by
  intro h
  have hn : p ∣ 2 := by exact_mod_cast h
  have hl := Nat.le_of_dvd (by decide : 0 < 2) hn
  have hpL := hp.two_le
  exact hp₂ (by omega)

theorem odd_prime_equal_squares {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {x y : ℤ} {s : ℕ} (hy : ¬ (p : ℤ) ∣ y) (h : (p : ℤ)^s ∣ x^2-y^2) :
    (p : ℤ)^s ∣ x-y ∨ (p : ℤ)^s ∣ x+y := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 := not_dvd_two hp hp₂
  rw [show x^2-y^2 = (x-y)*(x+y) by ring] at h
  by_cases hL : (p : ℤ) ∣ x-y
  · have hR : ¬ (p : ℤ) ∣ x+y := by
      intro hR
      have hh := dvd_sub hR hL
      rw [show x+y-(x-y)=2*y by ring] at hh
      exact hy ((hP.dvd_or_dvd hh).resolve_left hp2)
    exact Or.inl (hP.pow_dvd_of_dvd_mul_right s hR h)
  · exact Or.inr (hP.pow_dvd_of_dvd_mul_left s hL h)

private theorem two_pow_cancel_one {s : ℕ} {a b : ℤ} (ha : ¬ (4 : ℤ) ∣ a)
    (h : (2 : ℤ)^(s+1) ∣ a*b) : (2 : ℤ)^s ∣ b := by
  by_cases h2 : (2 : ℤ) ∣ a
  · obtain ⟨d, rfl⟩ := h2
    have hd : ¬ (2 : ℤ) ∣ d := by
      intro hh
      obtain ⟨e, he⟩ := hh
      exact ha ⟨e, by rw [he]; ring⟩
    rw [pow_succ', mul_assoc] at h
    exact Int.prime_two.pow_dvd_of_dvd_mul_left s hd
      ((mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp h)
  · exact (pow_dvd_pow _ (Nat.le_succ s)).trans
      (Int.prime_two.pow_dvd_of_dvd_mul_left (s+1) h2 h)

theorem two_equal_squares {x y : ℤ} {s : ℕ} (hy : ¬ (2 : ℤ) ∣ y)
    (h : (2 : ℤ)^(s+1) ∣ x^2-y^2) :
    (2 : ℤ)^s ∣ x-y ∨ (2 : ℤ)^s ∣ x+y := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring] at h
  by_cases hL : (4 : ℤ) ∣ x-y
  · have hR : ¬ (4 : ℤ) ∣ x+y := by
      intro hh
      obtain ⟨d, hd⟩ := dvd_sub hh hL
      exact hy ⟨d, by linarith⟩
    exact Or.inl (two_pow_cancel_one hR (by rwa [mul_comm]))
  · exact Or.inr (two_pow_cancel_one hL h)

private theorem val_not_dvd_prime {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    [NeZero (p^s)] (y : ZMod (p^s)) (hy : IsUnit y) :
    ¬ (p : ℤ) ∣ (y.val : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p^s) →+* ZMod p := ZMod.castHom (dvd_pow_self _ (by omega : s ≠ 0)) _
  intro h
  have hz : ((y.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have he : f y = ((y.val : ℤ) : ZMod p) := by
    calc
      _ = f (y.val : ZMod (p^s)) := congrArg f (ZMod.natCast_zmod_val y).symm
      _ = _ := by rw [map_natCast, Int.cast_natCast]
  exact (hy.map f).ne_zero (he.trans hz)

private theorem pow_dvd_of_zmod_squares {p s : ℕ} [NeZero (p^s)]
    (x y : ZMod (p^s)) (h : x^2 = y^2) :
    (p : ℤ)^s ∣ (x.val:ℤ)^2-(y.val:ℤ)^2 := by
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, sub_self]

theorem mod_odd_prime_power_eq_or_neg {p s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hs : 1 ≤ s)
    [NeZero (p^s)] (x y : ZMod (p^s)) (hy : IsUnit y) (h : x^2 = y^2) :
    x = y ∨ x = -y := by
  rcases odd_prime_equal_squares hp hp₂ (val_not_dvd_prime hp hs y hy)
    (pow_dvd_of_zmod_squares x y h) with hL|hR
  · left
    rw [← Nat.cast_pow] at hL
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hL
    push_cast at hh
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hh
  · right
    rw [← Nat.cast_pow] at hR
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hR
    push_cast at hh
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg] at hh

private theorem lift_two_sign {s : ℕ} [NeZero (2^(s+1))] {a b : ℤ}
    (h : (2 : ℤ)^s ∣ a-b) :
    (a : ZMod (2^(s+1))) = (b : ZMod (2^(s+1))) ∨
    (a : ZMod (2^(s+1))) = (b : ZMod (2^(s+1))) + (2^s : ℕ) := by
  obtain ⟨d,hd⟩ := h
  have hz' : (2 : ZMod (2^(s+1)))^(s+1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (2^(s+1)))
  have h₀ : d = 2*(d/2) ∨ d = 2*(d/2)+1 := by omega
  have aux (e : ℤ) (he : d = 2*(d/2)+e) :
      a-b = (2:ℤ)^(s+1)*(d/2)+(2:ℤ)^s*e := by
    conv_lhs => rw [hd, he]
    rw [pow_succ]
    ring
  rcases h₀ with h₀|h₀
  · left
    have he := congrArg (fun z : ℤ => (z : ZMod (2^(s+1)))) (aux 0 (by simpa using h₀))
    push_cast at he
    rw [hz', zero_mul, mul_zero, add_zero, sub_eq_zero] at he
    exact he
  · right
    have he := congrArg (fun z : ℤ => (z : ZMod (2^(s+1)))) (aux 1 h₀)
    push_cast at he
    rw [hz', zero_mul, mul_one, zero_add] at he
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using sub_eq_iff_eq_add'.mp he

theorem mod_two_power_four_possibilities (s : ℕ) [NeZero (2^(s+1))]
    (x y : ZMod (2^(s+1))) (hy : IsUnit y) (h : x^2 = y^2) :
    x = y ∨ x = y + (2^s : ℕ) ∨ x = -y ∨ x = -y + (2^s : ℕ) := by
  rcases two_equal_squares (val_not_dvd_prime Nat.prime_two (by omega : 1 ≤ s+1) y hy)
    (pow_dvd_of_zmod_squares x y h) with hL|hR
  · have hh := lift_two_sign hL
    rcases hh with hh|hh
    · exact Or.inl (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hh)
    · exact Or.inr (Or.inl (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hh))
  · rw [← sub_neg_eq_add] at hR
    have hh := lift_two_sign hR
    exact Or.inr (Or.inr (by simpa only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val] using hh))

theorem odd_prime_power_roots_card {p s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hs : 1 ≤ s)
    [NeZero (p^s)] (c : ZMod (p^s)) (hc : IsUnit c) :
    (Finset.univ.filter fun x : ZMod (p^s) => x^2 = c).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun x : ZMod (p^s) => x^2 = c
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  · have hyc : y^2 = c := (Finset.mem_filter.mp hy).2
    have hyu : IsUnit y := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).1 (by rw [hyc]; exact hc)
    refine (Finset.card_le_card (t := {y,-y}) ?_).trans Finset.card_le_two
    intro x hx
    have hxc : x^2 = c := (Finset.mem_filter.mp hx).2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      mod_odd_prime_power_eq_or_neg hp hp₂ hs x y hyu (hxc.trans hyc.symm)

theorem two_power_roots_card (s : ℕ) [NeZero (2^(s+1))]
    (c : ZMod (2^(s+1))) (hc : IsUnit c) :
    (Finset.univ.filter fun x : ZMod (2^(s+1)) => x^2 = c).card ≤ 4 := by
  classical
  let S := Finset.univ.filter fun x : ZMod (2^(s+1)) => x^2 = c
  change S.card ≤ 4
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  · have hyc : y^2 = c := (Finset.mem_filter.mp hy).2
    have hyu : IsUnit y := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).1 (by rw [hyc]; exact hc)
    let k : ZMod (2^(s+1)) := (2^s : ℕ)
    have hsub : S ⊆ {y,y+k,-y,-y+k} := by
      intro x hx
      have hxc : x^2 = c := (Finset.mem_filter.mp hx).2
      simpa only [k, Finset.mem_insert, Finset.mem_singleton] using
        mod_two_power_four_possibilities s x y hyu (hxc.trans hyc.symm)
    refine (Finset.card_le_card hsub).trans ?_
    have h1 := Finset.card_insert_le y ({y+k,-y,-y+k} : Finset _)
    have h2 := Finset.card_insert_le (y+k) ({-y,-y+k} : Finset _)
    have h3 : ({-y,-y+k} : Finset _).card ≤ 2 := Finset.card_le_two
    omega

#print axioms odd_prime_power_roots_card
#print axioms two_power_roots_card
end JKloosterman

open scoped BigOperators
namespace JKloosterman

def lowDigit {A B : ℕ} (x : ZMod (A*B)) : ZMod A := (x.val : ZMod A)
def highDigit {A B : ℕ} (x : ZMod (A*B)) : ZMod B := ((x.val / A : ℕ) : ZMod B)
def fromDigits {A B : ℕ} (u : ZMod A) (v : ZMod B) : ZMod (A*B) :=
  ((u.val + A*v.val : ℕ) : ZMod (A*B))

theorem fromDigits_val {A B : ℕ} [NeZero A] [NeZero B] (u : ZMod A) (v : ZMod B) :
    (fromDigits u v).val = u.val + A*v.val := by
  apply ZMod.val_natCast_of_lt
  calc
    u.val + A*v.val < A*(v.val+1) := by rw [Nat.mul_succ]; linarith [u.val_lt]
    _ ≤ A*B := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt v.val_lt)

theorem low_fromDigits {A B : ℕ} [NeZero A] [NeZero B] (u : ZMod A) (v : ZMod B) :
    lowDigit (fromDigits u v) = u := by
  simp [lowDigit, fromDigits_val]

theorem high_fromDigits {A B : ℕ} [NeZero A] [NeZero B] (u : ZMod A) (v : ZMod B) :
    highDigit (fromDigits u v) = v := by
  rw [highDigit, fromDigits_val, Nat.add_comm, Nat.mul_add_div (NeZero.pos A)]
  rw [Nat.div_eq_of_lt u.val_lt, add_zero, ZMod.natCast_zmod_val]

theorem from_low_high {A B : ℕ} [NeZero A] [NeZero B] (x : ZMod (A*B)) :
    fromDigits (lowDigit x) (highDigit x) = x := by
  have hb : x.val / A < B := (Nat.div_lt_iff_lt_mul (NeZero.pos A)).2 (by simpa [Nat.mul_comm] using x.val_lt)
  simp only [fromDigits, lowDigit, highDigit, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  rw [Nat.mod_add_div, ZMod.natCast_zmod_val]

noncomputable def digitEquiv (A B : ℕ) [NeZero A] [NeZero B] :
    ZMod A × ZMod B ≃ ZMod (A*B) where
  toFun uv := fromDigits uv.1 uv.2
  invFun x := (lowDigit x, highDigit x)
  left_inv uv := Prod.ext (low_fromDigits uv.1 uv.2) (high_fromDigits uv.1 uv.2)
  right_inv := from_low_high

def reduceRight (A B : ℕ) : ZMod (A*B) →+* ZMod B :=
  ZMod.castHom (dvd_mul_left B A) (ZMod B)

theorem conductor {A B : ℕ} [NeZero A] [NeZero B] (w : ZMod (A*B)) :
    ZMod.stdAddChar ((A : ZMod (A*B))*w) = ZMod.stdAddChar (reduceRight A B w) := by
  rw [← ZMod.natCast_zmod_val w]
  simp only [map_natCast]
  rw [← Nat.cast_mul]
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have ha : (A : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne A)
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne B)
  field_simp

theorem inverse_shift {R : Type*} [CommRing R] (u x : Rˣ) (h : R)
    (hx : (x:R) = (u:R)+h) (hh : h^2=0) :
    ((x⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ):R) - ((u⁻¹ : Rˣ):R)^2*h := by
  have hu : (u:R)*((u⁻¹:Rˣ):R)=1 := Units.mul_inv u
  have hv : (x:R)*((x⁻¹:Rˣ):R)=1 := Units.mul_inv x
  have he : (x:R)*(((u⁻¹:Rˣ):R)-((u⁻¹:Rˣ):R)^2*h)=1 := by
    rw [hx]
    linear_combination (1-((u⁻¹:Rˣ):R)*h)*hu - ((u⁻¹:Rˣ):R)^2*hh
  linear_combination (((u⁻¹:Rˣ):R)-((u⁻¹:Rˣ):R)^2*h)*hv - ((x⁻¹:Rˣ):R)*he

end JKloosterman

open scoped BigOperators
namespace JKloosterman

abbrev castDown {A B : ℕ} (h : B ∣ A) := ZMod.castHom h (ZMod B)

theorem low_eq_cast {A B : ℕ} [NeZero A] [NeZero B] (x : ZMod (A*B)) :
    lowDigit x = castDown (dvd_mul_right A B) x := by
  calc
    lowDigit x = castDown (dvd_mul_right A B) (↑x.val : ZMod (A*B)) :=
      (map_natCast _ _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val]

theorem fromDigits_isUnit_iff {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (u : ZMod (p^r)) (v : ZMod (p^s)) :
    IsUnit (fromDigits u v) ↔ IsUnit u := by
  constructor
  · intro h
    have hu := h.map (castDown (dvd_mul_right (p^r) (p^s)))
    rwa [← low_eq_cast, low_fromDigits] at hu
  · intro hu
    rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_natCast_iff_not_dvd_pow hp hr] at hu
    have hm : p ∣ p^r * v.val := dvd_mul_of_dvd_left
      (dvd_pow_self p (Nat.ne_of_gt hr)) _
    unfold fromDigits
    rw [ZMod.isUnit_iff_coprime, ← pow_add, Nat.coprime_pow_right_iff (by omega : 0 < r+s),
      Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_add_left hm]
    exact hu

private noncomputable def unitLift {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (u : (ZMod (p^r))ˣ) :
    (ZMod (p^r*p^s))ˣ :=
  ((fromDigits_isUnit_iff hp hr (u:ZMod (p^r)) (0:ZMod (p^s))).2 u.isUnit).unit

private noncomputable def digitUnitEquiv {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] :
    (ZMod (p^r))ˣ × ZMod (p^s) ≃ (ZMod (p^r*p^s))ˣ where
  toFun uv := ((fromDigits_isUnit_iff hp hr (uv.1:ZMod (p^r)) uv.2).2 uv.1.isUnit).unit
  invFun x := ((IsUnit.map (castDown (dvd_mul_right (p^r) (p^s))) x.isUnit).unit, highDigit (x:ZMod (p^r*p^s)))
  left_inv uv := by
    rcases uv with ⟨u,v⟩
    apply Prod.ext
    · apply Units.ext
      simp only [IsUnit.unit_spec, ← low_eq_cast, low_fromDigits]
    · simp only [IsUnit.unit_spec, high_fromDigits]
  right_inv x := by
    apply Units.ext
    simp only [IsUnit.unit_spec, ← low_eq_cast, from_low_high]

theorem castDown_fromDigits {A B : ℕ} [NeZero A] [NeZero B] (u : ZMod A) (v : ZMod B) :
    castDown (dvd_mul_right A B) (fromDigits u v) = u := by
  rw [← low_eq_cast, low_fromDigits]

theorem digit_square_zero {A B : ℕ} (h : B ∣ A) (v : ZMod B) :
    ((A : ZMod (A*B)) * (v.val : ZMod (A*B)))^2 = 0 := by
  have haz : ((A : ZMod (A*B))^2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rw [mul_pow, haz, zero_mul]

end JKloosterman

open scoped BigOperators
namespace JKloosterman

private noncomputable def critical {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (a b : ZMod (p^r*p^s)) (u : (ZMod (p^r))ˣ) :
    ZMod (p^s) :=
  reduceRight _ _ (a-b*((unitLift hp hr u)⁻¹ : (ZMod (p^r*p^s))ˣ).val^2)

private noncomputable def baseChar {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (a b : ZMod (p^r*p^s)) (u : (ZMod (p^r))ˣ) : ℂ :=
  ZMod.stdAddChar (a*(unitLift hp hr u).val+b*((unitLift hp hr u)⁻¹ : (ZMod (p^r*p^s))ˣ).val)

private theorem norm_baseChar {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (a b : ZMod (p^r*p^s)) (u : (ZMod (p^r))ˣ) :
    ‖baseChar hp hr a b u‖ = 1 := by
  unfold baseChar
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem phase_split {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (hsr : s ≤ r)
    (a b : ZMod (p^r*p^s)) (u : (ZMod (p^r))ˣ) (v : ZMod (p^s)) :
    let x := digitUnitEquiv hp hr (u,v)
    ZMod.stdAddChar (a*x.val+b*(x⁻¹).val) =
      baseChar hp hr a b u * ZMod.stdAddChar (critical hp hr a b u*v) := by
  dsimp only
  let U := unitLift (s:=s) hp hr u
  let X := digitUnitEquiv hp hr (u,v)
  let h : ZMod (p^r*p^s) := ((p^r : ℕ) : ZMod (p^r*p^s)) * (v.val : ZMod (p^r*p^s))
  have hx : X.val = U.val+h := by
    change ((fromDigits_isUnit_iff hp hr _ _).2 u.isUnit).unit.val = _
    rw [IsUnit.unit_spec]
    change fromDigits (u : ZMod (p^r)) v =
      ((fromDigits_isUnit_iff hp hr _ _).2 u.isUnit).unit.val + h
    rw [IsUnit.unit_spec]
    simp [fromDigits, h]
  have hh : h^2=0 := digit_square_zero (pow_dvd_pow p hsr) v
  have hi := inverse_shift U X h hx hh
  change ZMod.stdAddChar (a*X.val+b*(X⁻¹).val) = _
  rw [hx, hi]
  have he : a*(U.val+h)+b*((U⁻¹).val-(U⁻¹).val^2*h) =
      (a*U.val+b*(U⁻¹).val) +
        ((p^r : ℕ) : ZMod (p^r*p^s))*((v.val : ZMod (p^r*p^s))*(a-b*(U⁻¹).val^2)) := by
    dsimp [h]
    ring
  rw [he, AddChar.map_add_eq_mul, conductor]
  simp [baseChar, critical, U, map_mul, mul_comm]

private theorem power_sum_eval {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (hsr : s ≤ r) (a b : ZMod (p^r*p^s)) :
    kloosterman a b = ∑ u : (ZMod (p^r))ˣ,
      if critical hp hr a b u = 0 then baseChar hp hr a b u * (p^s : ℕ) else 0 := by
  classical
  unfold kloosterman
  rw [← (digitUnitEquiv (s:=s) hp hr).sum_comp, Fintype.sum_prod_type]
  simp_rw [phase_split hp hr hsr a b, ← Finset.mul_sum, stdChar_orthogonality]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp

private theorem power_norm_le_card {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (hsr : s ≤ r) (a b : ZMod (p^r*p^s)) :
    ‖kloosterman a b‖ ≤ ((Finset.univ.filter
      (fun u : (ZMod (p^r))ˣ => critical hp hr a b u = 0)).card : ℝ) * (p^s : ℕ) := by
  classical
  rw [power_sum_eval hp hr hsr a b, ← Finset.sum_filter]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_baseChar, Finset.sum_const, nsmul_eq_mul]

end JKloosterman

open scoped BigOperators
namespace JKloosterman

private theorem card_lifts_pow {p r s : ℕ} [NeZero p] (hsr : s ≤ r)
    (T : Finset (ZMod (p^r))ˣ) (S : Finset (ZMod (p^s)))
    (h : ∀ u ∈ T, castDown (pow_dvd_pow p hsr) u.val ∈ S) :
    T.card ≤ S.card * p^(r-s) := by
  classical
  have hp : 0 < p^s := NeZero.pos _
  have hs : p^s * p^(r-s) = p^r := by rw [← pow_add, Nat.add_sub_cancel' hsr]
  let f : (ZMod (p^r))ˣ → ZMod (p^s) × Fin (p^(r-s)) := fun u =>
    (castDown (pow_dvd_pow p hsr) u.val,
      ⟨u.val.val / (p^s), (Nat.div_lt_iff_lt_mul hp).2 (by
        rw [Nat.mul_comm, hs]; exact u.val.val_lt)⟩)
  have hc : T.card ≤ (S ×ˢ (Finset.univ : Finset (Fin (p^(r-s))))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      exact Finset.mem_product.mpr ⟨h u hu, Finset.mem_univ _⟩
    · intro u _ v _ e
      have h₁ := congrArg (fun w : ZMod (p^s) × Fin (p^(r-s)) => w.1.val) e
      have h₂ := congrArg (fun w : ZMod (p^s) × Fin (p^(r-s)) => w.2.val) e
      change u.val.val / (p^s) = v.val.val / (p^s) at h₂
      change (castDown (pow_dvd_pow p hsr) u.val).val =
        (castDown (pow_dvd_pow p hsr) v.val).val at h₁
      have hv (x : ZMod (p^r)) :
          (castDown (pow_dvd_pow p hsr) x).val = x.val % (p^s) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
      rw [hv, hv] at h₁
      apply Units.ext
      apply ZMod.val_injective _
      calc
        u.val.val = u.val.val % p^s + p^s*(u.val.val/p^s) := (Nat.mod_add_div _ _).symm
        _ = v.val.val % p^s + p^s*(v.val.val/p^s) := by rw [h₁,h₂]
        _ = v.val.val := Nat.mod_add_div _ _
  simpa using hc

private theorem critical_roots {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    [NeZero (p^r)] [NeZero (p^s)] (hsr : s ≤ r)
    (a : (ZMod (p^r*p^s))ˣ) (b : ZMod (p^r*p^s)) (u : (ZMod (p^r))ˣ)
    (hc : critical hp hr a.val b u = 0) :
    (castDown (pow_dvd_pow p hsr) u.val)^2 = reduceRight _ _ ((a⁻¹).val * b) := by
  let U := unitLift (s:=s) hp hr u
  let f := reduceRight (p^r) (p^s)
  let g := castDown (pow_dvd_pow p hsr)
  have hU : f U.val = g u.val := by
    change f (((fromDigits_isUnit_iff hp hr _ _).2 u.isUnit).unit.val) = _
    rw [IsUnit.unit_spec]
    simp only [fromDigits, ZMod.val_zero, mul_zero, add_zero, map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val u.val, map_natCast]
  have hi : f U.val * f (U⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have ha : f a.val * f (a⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  change f (a.val-b*(U⁻¹).val^2) = 0 at hc
  rw [map_sub, map_mul, map_pow, sub_eq_zero] at hc
  change (g u.val)^2 = f _
  rw [← hU, map_mul]
  linear_combination (f U.val)^2 * f (a⁻¹).val * hc
    + f (a⁻¹).val * f b * (1 + f U.val * f (U⁻¹).val) * hi
    - (f U.val)^2 * ha

private theorem critical_card_bound {p r s K : ℕ} [NeZero p]
    (hp : p.Prime) (hr : 0 < r) (hsr : s ≤ r)
    (a : (ZMod (p^r*p^s))ˣ) (b : ZMod (p^r*p^s))
    (hb : ∀ c : ZMod (p^s), IsUnit c →
      (Finset.univ.filter fun x : ZMod (p^s) => x^2=c).card ≤ K) :
    (Finset.univ.filter (fun u : (ZMod (p^r))ˣ =>
      critical hp hr a.val b u=0)).card ≤ K*p^(r-s) := by
  classical
  let T := Finset.univ.filter (fun u : (ZMod (p^r))ˣ => critical hp hr a.val b u=0)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with ht | ⟨u,hu⟩
  · simp [ht]
  let c := reduceRight (p^r) (p^s) ((a⁻¹).val*b)
  have hc : IsUnit c := by
    dsimp [c]
    rw [← critical_roots hp hr hsr a b u (Finset.mem_filter.mp hu).2]
    exact ((u.isUnit.map (castDown (pow_dvd_pow p hsr))).pow 2)
  let S := Finset.univ.filter (fun x : ZMod (p^s) => x^2=c)
  have hl : T.card ≤ S.card * p^(r-s) := by
    apply card_lifts_pow hsr T S
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, critical_roots hp hr hsr a b x
      (Finset.mem_filter.mp hx).2⟩
  exact hl.trans (Nat.mul_le_mul_right _ (hb c hc))

private theorem norm_bound_split {p r s K : ℕ} [NeZero p]
    (hp : p.Prime) (hr : 0 < r) (hsr : s ≤ r)
    (a : (ZMod (p^r*p^s))ˣ) (b : ZMod (p^r*p^s))
    (hb : ∀ c : ZMod (p^s), IsUnit c →
      (Finset.univ.filter fun x : ZMod (p^s) => x^2=c).card ≤ K) :
    ‖kloosterman a.val b‖ ≤ (K * p^r : ℕ) := by
  have h₁ := power_norm_le_card hp hr hsr a.val b
  have h₂ := critical_card_bound hp hr hsr a b hb
  have h₃ : (K*p^(r-s))*p^s = K*p^r := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hsr]
  refine h₁.trans ?_
  rw [← Nat.cast_mul, ← h₃]
  exact_mod_cast (Nat.mul_le_mul_right (p^s) h₂)

end JKloosterman

open scoped BigOperators
namespace JKloosterman

private theorem local_bound_aux {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero p] (a : (ZMod (p^m))ˣ) (b : ZMod (p^m)) :
    ‖kloosterman a.val b‖ ≤ ((if p = 2 then 4 else 2) * p^((m+1)/2) : ℕ) := by
  let r := (m+1)/2
  let s := m-r
  have hr : 0 < r := by dsimp [r]; omega
  have hs : 1 ≤ s := by dsimp [s,r]; omega
  have hsr : s ≤ r := by dsimp [s,r]; omega
  have he : m = r+s := by dsimp [s,r]; omega
  change ‖kloosterman a.val b‖ ≤ ((if p = 2 then 4 else 2) * p^r : ℕ)
  have H (N : ℕ) [NeZero N] (hN : N = p^r*p^s)
      (a' : (ZMod N)ˣ) (b' : ZMod N) :
      ‖kloosterman a'.val b'‖ ≤ ((if p = 2 then 4 else 2) * p^r : ℕ) := by
    subst N
    refine norm_bound_split hp hr hsr a' b' ?_
    intro c hc
    by_cases hp₂ : p = 2
    · subst p
      have hh (e : ℕ) [NeZero (2^e)] (he : 1 ≤ e) (x : ZMod (2^e)) (hx : IsUnit x) :
          (Finset.univ.filter fun y : ZMod (2^e) => y^2=x).card ≤ 4 := by
        cases e with
        | zero => omega
        | succ t => exact two_power_roots_card t x hx
      simpa using hh s hs c hc
    · simpa only [if_neg hp₂] using odd_prime_power_roots_card hp hp₂ hs c hc
  exact H (p^m) (by rw [← pow_add, ← he]) a b

theorem prime_power_local_bound {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero p] (a : (ZMod (p^m))ˣ) (b : ZMod (p^m)) :
    ‖kloosterman a.val b‖ ≤ (if p = 2 then (2:ℝ) else 1) *
      (m+1 : ℝ) * ((p^m : ℕ) : ℝ)^(3/4:ℝ) := by
  let r := (m+1)/2
  have hrn : 4*r ≤ 3*m := by dsimp [r]; omega
  have hrc : (r:ℝ) ≤ (m:ℝ)*(3/4) := by
    have h : (4:ℝ)*(r:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hrn
    linarith
  have hpone : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hx : (p:ℝ)^r ≤ ((p^m : ℕ) : ℝ)^(3/4:ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (p:ℝ) r, ← Real.rpow_natCast (p:ℝ) m,
      ← Real.rpow_mul (by positivity : 0 ≤ (p:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hpone hrc
  have h := local_bound_aux hp hm a b
  have hml : (2:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  change ‖kloosterman a.val b‖ ≤ _
  refine h.trans ?_
  push_cast at hx ⊢
  by_cases h2 : p=2
  · rw [if_pos h2, if_pos h2]
    calc
      (4:ℝ)*(p:ℝ)^r ≤ 4*((p:ℝ)^m)^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_left hx (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (show (4:ℝ) ≤ 2*((m:ℝ)+1) by linarith) (by positivity)
  · rw [if_neg h2, if_neg h2, one_mul]
    calc
      (2:ℝ)*(p:ℝ)^r ≤ 2*((p:ℝ)^m)^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_left hx (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hml (by positivity)

#print axioms prime_power_local_bound

end JKloosterman

namespace JKloosterman
theorem prime_pow_divisor_bound {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero p] (a : (ZMod (p^m))ˣ) (b : ZMod (p^m)) :
    ‖kloosterman a.val b‖ ≤ (if p = 2 then (2:ℝ) else 1) *
      ((p^m).divisors.card : ℝ) * ((p^m : ℕ) : ℝ)^(3/4:ℝ) := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_add, Nat.cast_one]
  by_cases hm' : 2 ≤ m
  · exact prime_power_local_bound hp hm' a b
  · have hm1 : m = 1 := by omega
    subst m
    simp only [pow_one, Nat.cast_one, one_add_one_eq_two]
    have hprime : Nat.Prime (p^1) := by simpa using hp
    let : Fact (Nat.Prime (p^1)) := ⟨hprime⟩
    calc
      ‖kloosterman a.val b‖ ≤ 2*((p^1 : ℕ) : ℝ)^(3/4:ℝ) :=
        prime_bound a.val b a.ne_zero
      _ ≤ _ := by
        rw [pow_one]
        split_ifs
        · nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ p by positivity) (3/4)]
        · simp
#print axioms prime_pow_divisor_bound
end JKloosterman



open scoped BigOperators
namespace JKloosterman

private abbrev leftProj (m n : ℕ) := castDown (dvd_mul_right m n)
private abbrev rightProj (m n : ℕ) := reduceRight m n

private theorem crt_left {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod (m*n)) : (ZMod.chineseRemainder h x).1 = leftProj m n x := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, map_natCast]
  rfl

private theorem crt_right {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod (m*n)) : (ZMod.chineseRemainder h x).2 = rightProj m n x := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, map_natCast]
  rfl

private theorem conductor_left {m n : ℕ} [NeZero m] [NeZero n] (w : ZMod (m*n)) :
    ZMod.stdAddChar ((n : ZMod (m*n))*w) = ZMod.stdAddChar (leftProj m n w) := by
  rw [← ZMod.natCast_zmod_val w]
  simp only [map_natCast]
  rw [← Nat.cast_mul]
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  field_simp

private def twistL {m n : ℕ} (h : m.Coprime n) : (ZMod m)ˣ :=
  (ZMod.unitOfCoprime n h.symm)⁻¹
private def twistR {m n : ℕ} (h : m.Coprime n) : (ZMod n)ˣ :=
  (ZMod.unitOfCoprime m h)⁻¹

theorem stdChar_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.stdAddChar x =
      ZMod.stdAddChar ((twistL h).val * leftProj m n x) *
      ZMod.stdAddChar ((twistR h).val * rightProj m n x) := by
  let L := (twistL h).val * leftProj m n x
  let R := (twistR h).val * rightProj m n x
  have hz₁ : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hz₂ : (m : ZMod m) = 0 := ZMod.natCast_self m
  have hl : (n : ZMod m) * (twistL h).val = 1 :=
    (ZMod.unitOfCoprime n h.symm).mul_inv
  have hr : (m : ZMod n) * (twistR h).val = 1 :=
    (ZMod.unitOfCoprime m h).mul_inv
  have he : x = (n : ZMod (m*n))*(L.val : ZMod (m*n)) +
      (m : ZMod (m*n))*(R.val : ZMod (m*n)) := by
    apply (ZMod.chineseRemainder h).injective
    apply Prod.ext
    · rw [crt_left h x, crt_left h]
      simp only [map_add, map_mul, map_natCast, hz₂, zero_mul, add_zero, ZMod.natCast_zmod_val]
      change _ = (n : ZMod m) * ((twistL h).val * leftProj m n x)
      rw [← mul_assoc, hl, one_mul]
    · rw [crt_right h x, crt_right h]
      simp only [map_add, map_mul, map_natCast, hz₁, zero_mul, zero_add, ZMod.natCast_zmod_val]
      change _ = (m : ZMod n) * ((twistR h).val * rightProj m n x)
      rw [← mul_assoc, hr, one_mul]
  calc
    ZMod.stdAddChar x = ZMod.stdAddChar ((n : ZMod (m*n))*(L.val : ZMod (m*n)) +
      (m : ZMod (m*n))*(R.val : ZMod (m*n))) := congrArg _ he
    _ = _ := by
      rw [AddChar.map_add_eq_mul, conductor_left, conductor]
      simp only [map_natCast, ZMod.natCast_zmod_val]
      rfl

private noncomputable def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private theorem crtUnits_left {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (u : (ZMod (m*n))ˣ) : (crtUnits h u).1.val = leftProj m n u.val :=
  crt_left h u.val

private theorem crtUnits_right {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (u : (ZMod (m*n))ˣ) : (crtUnits h u).2.val = rightProj m n u.val :=
  crt_right h u.val

theorem kloosterman_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (a b : ZMod (m*n)) :
    kloosterman a b =
    kloosterman (leftProj m n a * (twistL h).val) (leftProj m n b * (twistL h).val) *
      kloosterman (rightProj m n a * (twistR h).val) (rightProj m n b * (twistR h).val) := by
  classical
  let f (u : (ZMod m)ˣ) := ZMod.stdAddChar
    ((leftProj m n a * (twistL h).val)*u.val + (leftProj m n b * (twistL h).val)*(u⁻¹).val)
  let g (u : (ZMod n)ˣ) := ZMod.stdAddChar
    ((rightProj m n a * (twistR h).val)*u.val + (rightProj m n b * (twistR h).val)*(u⁻¹).val)
  let F (u : (ZMod m)ˣ × (ZMod n)ˣ) := f u.1 * g u.2
  change (∑ u : (ZMod (m*n))ˣ, ZMod.stdAddChar (a*u.val+b*(u⁻¹).val)) =
    (∑ u, f u) * (∑ u, g u)
  calc
    _ = ∑ u : (ZMod (m*n))ˣ, F (crtUnits h u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [stdChar_crt h]
      simp only [map_add, map_mul]
      rw [← crtUnits_left h u, ← crtUnits_left h u⁻¹, ← crtUnits_right h u, ← crtUnits_right h u⁻¹,
        map_inv]
      have hL : ((crtUnits h u)⁻¹).1 = ((crtUnits h u).1)⁻¹ := rfl
      have hR : ((crtUnits h u)⁻¹).2 = ((crtUnits h u).2)⁻¹ := rfl
      rw [hL, hR]
      dsimp only [F, f, g]
      congr 1 <;> congr 1 <;> ring
    _ = ∑ v, F v := (crtUnits h).toEquiv.sum_comp F
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [F, Finset.mul_sum]

end JKloosterman


open scoped BigOperators
namespace JKloosterman

private noncomputable def parityFactor (k : ℕ) : ℝ := if Odd k then 1 else 2

private theorem parityFactor_mul {m n : ℕ} (h : m.Coprime n) :
    parityFactor (m*n) = parityFactor m * parityFactor n := by
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [parityFactor, Nat.odd_mul, hm, hn]
  have hm2 : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hm)
  have hn2 : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
  have hg := Nat.dvd_gcd hm2 hn2
  rw [h.gcd_eq_one] at hg
  norm_num at hg

private noncomputable def target (k : ℕ) : ℝ :=
  parityFactor k * (k.divisors.card : ℝ) * (k:ℝ)^(3/4:ℝ)

private theorem target_nonneg (k : ℕ) : 0 ≤ target k := by
  unfold target parityFactor
  split_ifs <;> positivity

private theorem target_mul {m n : ℕ} (h : m.Coprime n) :
    target (m*n) = target m * target n := by
  unfold target
  rw [parityFactor_mul h, h.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

private theorem kloosterman_one (a b : ZMod 1) : kloosterman a b = 1 := by
  let : Unique ((ZMod 1)ˣ) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  unfold kloosterman
  have hz (u : (ZMod 1)ˣ) : a*u.val + b*(u⁻¹).val = 0 := Subsingleton.elim _ _
  simp [hz]

theorem kloosterman_bound_parity (k : ℕ) [NeZero k] (a : (ZMod k)ˣ) (b : ZMod k) :
    ‖kloosterman a.val b‖ ≤ target k := by
  let P (k : ℕ) := ∀ [NeZero k] (a : (ZMod k)ˣ) (b : ZMod k), ‖kloosterman a.val b‖ ≤ target k
  have hp0 : P 0 := by
    intro inst _ _
    exact (NeZero.ne 0 rfl).elim
  have hpP (p m : ℕ) (hp : p.Prime) : P (p^m) := by
    cases m with
    | zero =>
      have hone : P 1 := by
        intro inst a b
        rw [kloosterman_one]
        norm_num [target, parityFactor]
      rw [pow_zero]
      exact @hone
    | succ m =>
      intro inst a b
      let : NeZero p := ⟨hp.ne_zero⟩
      have hf : parityFactor (p^(m+1)) = if p=2 then (2:ℝ) else 1 := by
        simp only [parityFactor, Nat.odd_pow_iff (by omega : m+1 ≠ 0)]
        rcases hp.eq_two_or_odd with h|h
        · simp [h]
        · have hs : p ≠ 2 := by rintro rfl; norm_num at h
          have ho : Odd p := Nat.odd_iff.mpr h
          simp [ho, hs]
      simpa only [target, hf] using prime_pow_divisor_bound hp (by omega : 1 ≤ m+1) a b
  have hpC (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (h : m.Coprime n)
      (ihm : P m) (ihn : P n) : P (m*n) := by
    intro inst a b
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    let al := (Units.map (leftProj m n).toMonoidHom a) * twistL h
    let ar := (Units.map (rightProj m n).toMonoidHom a) * twistR h
    rw [kloosterman_crt h, norm_mul]
    exact (mul_le_mul (ihm al _) (ihn ar _) (norm_nonneg _) (target_nonneg m)).trans
      (target_mul h).ge
  have H : P k := Nat.recOnPrimeCoprime (motive := P) hp0 hpP hpC k
  exact H a b

theorem kloosterman_bound (k : ℕ) [NeZero k] (a : (ZMod k)ˣ) (b : ZMod k) :
    ‖kloosterman a.val b‖ ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
  refine (kloosterman_bound_parity k a b).trans ?_
  unfold target parityFactor
  split_ifs
  · gcongr; norm_num
  · rfl

noncomputable def rademacherKloosterman (n k : ℕ) : ℝ :=
  if hk : k = 0 then 0 else
    let : NeZero k := ⟨hk⟩
    (kloosterman (-1 : ZMod k) (n : ZMod k)).re

theorem rademacherKloosterman_bound (n k : ℕ) (hk : 0 < k) :
    |rademacherKloosterman n k| ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
  have h0 := Nat.ne_of_gt hk
  let : NeZero k := ⟨h0⟩
  rw [rademacherKloosterman, dif_neg h0]
  exact (Complex.abs_re_le_norm _).trans (kloosterman_bound k (-1 : (ZMod k)ˣ) _)

end JKloosterman


namespace JKloosterman

theorem rademacherKloosterman_tail (n : ℕ) :
    Summable (fun j : ℕ => |rademacherKloosterman n (j+2)|/((j:ℝ)+2)^2) ∧
      (∑' j : ℕ, |rademacherKloosterman n (j+2)|/((j:ℝ)+2)^2) ≤ 48 :=
  JDivisor.weighted_budget (fun k hk => rademacherKloosterman_bound n k (by omega))

theorem rademacherKloosterman_budget :
    JTwoTerm.KloostermanBudget rademacherKloosterman := by
  intro n _
  obtain ⟨hs, hb⟩ := rademacherKloosterman_tail n
  exact ⟨hs, hb.trans (by norm_num)⟩

#print axioms stdChar_crt
#print axioms kloosterman_crt
#print axioms kloosterman_bound
#print axioms rademacherKloosterman_tail
#print axioms rademacherKloosterman_budget
end JKloosterman

namespace OMA.S_oeis_a000521

theorem a_strict_log_concave_of_classical_rademacher
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ))
      JKloosterman.rademacherKloosterman) {n : ℕ} (hn : 1 ≤ n) :
    a (n - 1) * a (n + 1) < a n ^ 2 :=
  a_strict_log_concave_of_rademacher hR JKloosterman.rademacherKloosterman_budget hn

theorem a_ratio_strict_decreasing_of_classical_rademacher
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ))
      JKloosterman.rademacherKloosterman) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n :=
  a_ratio_strict_decreasing_of_rademacher hR JKloosterman.rademacherKloosterman_budget n

#check a_strict_log_concave_of_classical_rademacher
#check a_ratio_strict_decreasing_of_classical_rademacher
#print axioms a_strict_log_concave_of_classical_rademacher
#print axioms a_ratio_strict_decreasing_of_classical_rademacher
end OMA.S_oeis_a000521
