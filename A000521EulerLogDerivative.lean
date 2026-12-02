import A000521KolbergMod25

/-! Formal logarithmic differentiation of the Euler product over a commutative ring. -/

namespace A000521EulerLogDerivative
open PowerSeries A000521TriangularConclude

variable {R : Type*} [CommRing R]
noncomputable def E (P : (PowerSeries R)) : (PowerSeries R) := X * derivative R P

theorem coeff_E (P : (PowerSeries R)) (n : ℕ) :
    coeff n (E P) = (n : R) * coeff n P := by
  cases n with
  | zero => simp [E]
  | succ n =>
    unfold E
    rw [← pow_one (X : (PowerSeries R)), coeff_X_pow_mul', if_pos (by omega),
      show n + 1 - 1 = n by omega, coeff_derivative]
    push_cast
    ring

private theorem E_mul (P Q : (PowerSeries R)) : E (P * Q) = E P * Q + P * E Q := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

private theorem E_one : E (1 : (PowerSeries R)) = 0 := by simp [E]

private theorem E_sub (P Q : (PowerSeries R)) : E (P - Q) = E P - E Q := by
  simp [E, mul_sub]

private theorem E_pow (P : (PowerSeries R)) (k : ℕ) : E (P ^ k) = (k : (PowerSeries R)) * P ^ (k - 1) * E P := by
  rw [E, derivative_pow, E]
  ring

private theorem E_X_pow (k : ℕ) : E ((X : (PowerSeries R)) ^ k) = C (k : R) * X ^ k := by
  ext n
  rw [coeff_E, coeff_C_mul, coeff_X_pow]
  split <;> simp_all

noncomputable def geo : (PowerSeries R) := PowerSeries.mk fun _ => 1

private theorem geo_mul : geo * (1 - (X : (PowerSeries R))) = 1 := by
  ext n
  unfold geo
  rw [mul_sub, mul_one, map_sub, coeff_mk, ← pow_one (X : (PowerSeries R)), coeff_mul_X_pow', coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, show 1 ≤ n by omega]

noncomputable def lambert (k : ℕ) (hk : k ≠ 0) : (PowerSeries R) :=
  C (k : R) * X ^ k * expand k hk geo

private theorem lambert_mul (k : ℕ) (hk : k ≠ 0) :
    lambert k hk * (1 - (X : (PowerSeries R)) ^ k) = C (k : R) * X ^ k := by
  have hh := congrArg (expand k hk (R := R)) geo_mul
  rw [map_mul, map_sub, map_one, expand_X] at hh
  rw [lambert, mul_assoc, hh, mul_one]

private theorem coeff_lambert (k n : ℕ) (hk : k ≠ 0) :
    coeff n (lambert k hk) = if k ≤ n ∧ k ∣ n then (k : R) else 0 := by
  rw [lambert, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [if_pos h, coeff_expand, geo, coeff_mk]
    have he : k ∣ n - k ↔ k ∣ n := by
      have ha : n - k + k = n := Nat.sub_add_cancel h
      have hb : k ∣ n - k ↔ k ∣ n - k + k := Nat.dvd_add_iff_left (dvd_refl k)
      rwa [ha] at hb
    by_cases hd : k ∣ n <;> simp [h, hd, he]
  · simp [h]

noncomputable def Apart (N : ℕ) : (PowerSeries R) := ∑ k ∈ Finset.range N, lambert (k + 1) (by omega)

noncomputable def A : (PowerSeries R) :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 n : R)

private theorem coeff_Apart (n N : ℕ) (hn : n ≤ N) : coeff n (Apart (R := R) N) = coeff n A := by
  classical
  rw [Apart, map_sum, A, coeff_mk, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp only [coeff_lambert, pow_one]
  let f : ℕ → R := fun k => if k ≤ n ∧ k ∣ n then (k : R) else 0
  change (∑ k ∈ Finset.range N, f (k+1)) = ∑ d ∈ n.divisors, (d : R)
  have f0 : f 0 = 0 := by simp [f]
  rw [← add_zero (∑ k ∈ Finset.range N, f (k+1)), ← f0, ← Finset.sum_range_succ']
  symm
  calc
    (∑ d ∈ n.divisors, (d : R)) = ∑ d ∈ n.divisors, f d := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [f, Nat.divisor_le hd, Nat.dvd_of_mem_divisors hd]
    _ = _ := by
      apply Finset.sum_subset
      · intro d hd
        exact Finset.mem_range.mpr (by have hh := Nat.divisor_le hd; omega)
      · intro d _ hd
        by_cases hz : n = 0
        · subst n
          by_cases h : d = 0 <;> simp [f, h]
        · by_cases hh : d ∣ n
          · exact (hd (Nat.mem_divisors.mpr ⟨hh,hz⟩)).elim
          · simp [f, hh]

private theorem E_trunc (N : ℕ) :
    E (eulerTrunc 1 1 N : PowerSeries R) = - Apart N * eulerTrunc 1 1 N := by
  induction N with
  | zero => simp [eulerTrunc, Apart, E_one]
  | succ N ih =>
    have ht : eulerTrunc 1 1 (N+1) = eulerTrunc 1 1 N * (1 - (X : (PowerSeries R)) ^ (N+1)) := by
      simp [eulerTrunc, Finset.prod_range_succ]
    have hA : Apart (R := R) (N+1) = Apart N + lambert (N+1) (by omega) := by
      simp [Apart, Finset.sum_range_succ]
    rw [ht, hA, E_mul, ih, E_sub, E_one, E_X_pow, zero_sub]
    linear_combination (eulerTrunc 1 1 N : PowerSeries R) * lambert_mul (R := R) (N+1) (by omega)

theorem E_F : E (eulerSeries 1 1 : PowerSeries R) = - A * eulerSeries 1 1 := by
  ext n
  have hh := congrArg (coeff n) (E_trunc (R := R) n)
  rw [coeff_E, coeff_eulerTrunc_eq_full 1 1 n n (by decide) le_rfl] at hh
  rw [coeff_E, hh]
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [map_neg, map_neg, coeff_Apart p.1 n (by omega),
    coeff_eulerTrunc_eq_full 1 1 n p.2 (by decide) (by omega)]


theorem E_D : E (eulerSeries 1 24 : PowerSeries R) =
    -24 * A * eulerSeries 1 24 := by
  rw [← euler_pow (by decide : 0 < 1) 24, E_pow, E_F]
  rw [show (eulerSeries 1 1 : PowerSeries R)^24 = (eulerSeries 1 1)^23 * eulerSeries 1 1
    by rw [← pow_succ]]
  push_cast
  ring

theorem E_map_denom :
    E (PowerSeries.map (Int.castRingHom R) OMA.S_oeis_a000521.D) =
      -24 * A * PowerSeries.map (Int.castRingHom R) OMA.S_oeis_a000521.D := by
  have hD : OMA.S_oeis_a000521.D = (eulerSeries 1 24 : PowerSeries ℤ) := by
    ext n
    simp [OMA.S_oeis_a000521.D, eulerSeries, eulerTrunc]
  rw [hD, map_eulerSeries, E_D]

#print axioms E_map_denom

#print axioms E_F
#print axioms E_D
end A000521EulerLogDerivative
