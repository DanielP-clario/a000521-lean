import A000521EulerLogDerivative
import A000521Periodic

/-! The modulo-thirteen case of MathOverflow 257886, part 1. -/

namespace A000521Mod13Arithmetic

open scoped ArithmeticFunction.sigma

theorem sigma_one_not_eventually_periodic (N L : ℕ) (hL : 0 < L)
    (period : ∀ n ≥ N, (σ 1 (n+L) : ZMod 13) = (σ 1 n : ZMod 13)) : False := by
  obtain ⟨p,hp,hpgt,hmod⟩ := Nat.exists_prime_gt_modEq_one 13
    (k := 13*L) (by positivity)
  have hc : (p : ZMod 13) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 13).2 (hmod.of_dvd (dvd_mul_right 13 L))
  have hs₁ (k : ℕ) : (σ 1 (13^k) : ZMod 13) = 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 13), Nat.cast_sum,
      Finset.sum_range_succ']
    simp [pow_succ, show (13 : ZMod 13) = 0 by decide]
  have hs₂ : (σ 1 (p^12) : ZMod 13) = 0 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp [hc, show (13 : ZMod 13) = 0 by decide]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt N (by decide : 1 < (13 : ℕ))
  let m := 13^k
  have hm : N ≤ m := hk.le
  have hcop : m.Coprime (p^12) :=
    ((Nat.coprime_primes (by decide : Nat.Prime 13) hp).2 (by omega)).pow _ _
  have hsv : (σ 1 (m * p^12) : ZMod 13) = 0 := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Nat.cast_mul,hs₂,mul_zero]
  have hmle : m ≤ m*p^12 := by
    exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
  have he : m ≡ m*p^12 [MOD L] := by
    have hh := ((hmod.of_dvd (dvd_mul_left L 13)).pow 12).mul_left m
    simpa only [one_pow,mul_one] using hh.symm
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hmle).mp he
  have ha' : m*p^12 = m + L*a := by omega
  have hp0 (b : ℕ) : (σ 1 (m+L*b) : ZMod 13) = (σ 1 m : ZMod 13) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period (m+L*b) (by omega), ih]
  have H := hp0 a
  rw [← ha', hsv, hs₁ k] at H
  exact (by decide : (0 : ZMod 13) ≠ 1) H

#print axioms sigma_one_not_eventually_periodic
end A000521Mod13Arithmetic

section
namespace A000521Mod13
open PowerSeries A000521EulerLogDerivative
open OMA.S_oeis_a000521 (qj D E4 E12Z)

abbrev R13 := PowerSeries (ZMod 13)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 13))
noncomputable abbrev Q : R13 := red qj - 5 * X

private theorem red_E12Z : red E12Z = (2 : R13) := by
  rw [← map_ofNat (C (R := ZMod 13)) 2]
  ext n
  by_cases hn : n = 0
  · subst n
    simp [E12Z, show (691 : ZMod 13) = 2 by decide]
  · simp [E12Z, PowerSeries.coeff_C, hn, show (65520 : ZMod 13) = 0 by decide]

private theorem D0 : coeff 0 D = 1 := by simp [D]

theorem Q_mul_D : Q * red D = 1 := by
  have hj : qj * D = E4^3 := by
    have hD : constantCoeff D = ((1 : ℤˣ) : ℤ) := by
      change constantCoeff D = (1 : ℤ)
      exact (coeff_zero_eq_constantCoeff_apply D).symm.trans D0
    rw [qj, mul_assoc, invOfUnit_mul _ _ hD, mul_one]
  have hq := congrArg red hj
  rw [map_mul, map_pow] at hq
  have h := congrArg red OMA.S_oeis_a000521.E12Z_eq_E4_cube_sub_delta
  simp only [red_E12Z, map_sub, map_mul, map_pow, map_X, map_ofNat] at h
  have h691 : (691 : R13) = 2 := by
    rw [← map_ofNat (C (R := ZMod 13)) 691, show (691 : ZMod 13) = 2 by decide, map_ofNat]
  have h432 : (432000 : R13) = 10 := by
    rw [← map_ofNat (C (R := ZMod 13)) 432000,
      show (432000 : ZMod 13) = 10 by decide, map_ofNat]
  rw [h691, h432, ← hq] at h
  have hc2 : (7 : R13)*2=1 := by
    rw [← map_ofNat (C (R := ZMod 13)) 7, ← map_ofNat (C (R := ZMod 13)) 2,
      ← map_mul, show (7 : ZMod 13)*2=1 by decide, map_one]
  have hc10 : (7 : R13)*10=5 := by
    rw [← map_ofNat (C (R := ZMod 13)) 7, ← map_ofNat (C (R := ZMod 13)) 10,
      ← map_mul, show (7 : ZMod 13)*10=5 by decide, map_ofNat]
  calc
    Q * red D = 7*(2*(red qj*red D)-10*(X*red D)) := by
      change (red qj - 5*X)*red D = _
      rw [mul_sub, ← mul_assoc, ← mul_assoc (7 : R13) 10, hc2, hc10, one_mul]
      ring
    _ = 1 := by rw [← h,hc2]

theorem E_Q : E Q = 24 * A * Q := by
  have h := congrArg (E (R := ZMod 13)) Q_mul_D
  have hmul : E (Q * red D) = E Q * red D + Q * E (red D) := by
    simp only [E, Derivation.leibniz, smul_eq_mul]
    ring
  rw [hmul,E_map_denom, show E (1 : R13) = 0 by simp [E]] at h
  have h' : E Q * red D = 24 * A * (Q*red D) := by linear_combination h
  rw [Q_mul_D,mul_one] at h'
  calc
    E Q = (E Q * red D) * Q := by
      rw [mul_assoc, mul_comm (red D) Q, Q_mul_D, mul_one]
    _ = _ := by rw [h']

private theorem Q_coeff_zero : coeff 0 Q = 1 := by
  have hd : coeff 0 (red D) = 1 := by rw [coeff_map,D0]; simp
  have h := congrArg (coeff 0) Q_mul_D
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply Q,
    ← coeff_zero_eq_constantCoeff_apply (red D), hd, mul_one, coeff_one, if_pos rfl] at h
  exact h

theorem infinitely_many_coefficients_not_dvd_thirteen :
    Set.Infinite {n : ℕ | ¬ (13 : ℤ) ∣ coeff (n+1) qj} := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  have ht (n : ℕ) (hn : B+1 < n) : coeff n Q = 0 := by
    have hd : (13 : ℤ) ∣ coeff ((n-1)+1) qj := by
      by_contra hnz
      have hh : n-1 ≤ B := hB hnz
      omega
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff ((n-1)+1) qj) 13).2 hd
    rw [show (n-1)+1=n by omega] at hc
    change coeff n (red qj-5*X) = 0
    rw [map_sub,coeff_map]
    change ((coeff n qj :

ℤ) : ZMod 13) - _ = _
    rw [hc, ← map_ofNat (C (R := ZMod 13)) 5,
      coeff_C_mul,coeff_X,if_neg (by omega : n ≠ 1),mul_zero,sub_zero]
  have hprod (n : ℕ) (hn : B+1 < n) : coeff n (Q*A) = 0 := by
    have h := congrArg (coeff n) E_Q
    rw [coeff_E, ht n hn, mul_zero, mul_assoc, mul_comm A Q,
      ← map_ofNat (C (R := ZMod 13)) 24, coeff_C_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by decide)
  obtain ⟨N,L,hL,h⟩ := A000521Periodic.coeff_periodic (K := ZMod 13) Q A (B+1)
    ht (by rw [Q_coeff_zero]; decide) hprod
  apply A000521Mod13Arithmetic.sigma_one_not_eventually_periodic N L hL
  intro n hn
  simpa only [A, coeff_mk] using h n hn

#print axioms Q_mul_D
#print axioms E_Q
#print axioms infinitely_many_coefficients_not_dvd_thirteen
end A000521Mod13
end
