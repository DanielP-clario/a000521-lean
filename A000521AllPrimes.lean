import A000521Ramanujan
import A000521SmallPrimeCases
import A000521Periodic

/-! Infinitude modulo every prime via the nonperiodicity of divisor sums. -/

set_option warningAsError true

namespace A000521AllPrimes
open PowerSeries A000521EulerLogDerivative A000521Ramanujan
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a000521 (qj)
local notation "θ" => A000521EulerLogDerivative.E

theorem sigma_one_not_eventually_periodic_prime {p : ℕ} (hp : p.Prime)
    (N L : ℕ) (hL : 0 < L)
    (period : ∀ n ≥ N, (σ 1 (n+L) : ZMod p) = (σ 1 n : ZMod p)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hqgt,hmod⟩ := Nat.exists_prime_gt_modEq_one p
    (k := p*L) (Nat.mul_pos hp.pos hL).ne'
  have hc : (q : ZMod p) = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' q 1 p).2 (hmod.of_dvd (dvd_mul_right p L))
  have hs₁ (k : ℕ) : (σ 1 (p^k) : ZMod p) = 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum,
      Finset.sum_range_succ']
    simp [pow_succ]
  have hs₂ : (σ 1 (q^(p-1)) : ZMod p) = 0 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, Nat.cast_sum,
      Nat.sub_add_cancel hp.pos]
    simp [hc]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt N hp.one_lt
  let m := p^k
  have hm : N ≤ m := hk.le
  have hcop : m.Coprime (q^(p-1)) :=
    ((Nat.coprime_primes hp hq).2 (by omega)).pow _ _
  have hsv : (σ 1 (m * q^(p-1)) : ZMod p) = 0 := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Nat.cast_mul,hs₂,mul_zero]
  have hmle : m ≤ m*q^(p-1) := Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)
  have he : m ≡ m*q^(p-1) [MOD L] := by
    have hh := ((hmod.of_dvd (dvd_mul_left L p)).pow (p-1)).mul_left m
    simpa only [one_pow,mul_one] using hh.symm
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hmle).mp he
  have ha' : m*q^(p-1) = m + L*a := by omega
  have hp0 (b : ℕ) : (σ 1 (m+L*b) : ZMod p) = (σ 1 m : ZMod p) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period (m+L*b) (by omega), ih]
  have H := hp0 a
  rw [← ha', hsv, hs₁ k] at H
  exact zero_ne_one H

private def Short {K : Type*} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ B : ℕ, ∀ n > B, coeff n f = 0

private theorem Short.mul {K : Type*} [CommRing K] {f g : PowerSeries K}
    (hf : Short f) (hg : Short g) : Short (f*g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B+C,fun n hn => ?_⟩
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  by_cases hb : B < i.1
  · rw [hB _ hb, zero_mul]
  · rw [hC _ (by omega), mul_zero]

private theorem Short.sub {K : Type*} [CommRing K] {f g : PowerSeries K}
    (hf : Short f) (hg : Short g) : Short (f-g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨max B C, fun n hn => by rw [map_sub, hB _ (by omega), hC _ (by omega), sub_zero]⟩

private theorem Short.add {K : Type*} [CommRing K] {f g : PowerSeries K}
    (hf : Short f) (hg : Short g) : Short (f+g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨max B C, fun n hn => by rw [map_add, hB _ (by omega), hC _ (by omega), add_zero]⟩

private theorem Short.theta {K : Type*} [CommRing K] {f : PowerSeries K} (hf : Short f) :
    Short (θ f) := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨B,fun n hn => by rw [coeff_E, hB _ hn, mul_zero]⟩

private theorem short_C {K : Type*} [CommRing K] (c : K) :
    Short (C c) := ⟨0,fun n hn => by rw [PowerSeries.coeff_C, if_neg (by omega)]⟩

private theorem short_X {K : Type*} [CommRing K] :
    Short (X : PowerSeries K) := ⟨1,fun n hn => by rw [coeff_X, if_neg (by omega)]⟩

private theorem mod24_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (24 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 24 := (ZMod.natCast_eq_zero_iff 24 p).mp h
  have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hd
  interval_cases p <;> simp_all +decide

theorem infinitely_many_coefficients_not_dvd_prime_ge_five {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    Set.Infinite {n : ℕ | ¬ (p : ℤ) ∣ coeff (n+1) qj} := by
  let : Fact p.Prime := ⟨hp⟩
  let red := PowerSeries.map (Int.castRingHom (ZMod p))
  have hrθ (f : PowerSeries ℤ) : red (θ f) = θ (red f) := by
    ext n
    change coeff n (PowerSeries.map _ (θ f)) = _
    rw [coeff_map, coeff_E, coeff_E]
    change (Int.castRingHom (ZMod p)) ((n : ℤ) * coeff n f) =
      (n : ZMod p) * coeff n (PowerSeries.map _ f)
    rw [coeff_map, map_mul, map_natCast]
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  have hP : Short (red qj) := by
    refine ⟨B+1, fun n hn => ?_⟩
    have hd : (p : ℤ) ∣ coeff ((n-1)+1) qj := by
      by_contra hnz
      have hh : n-1 ≤ B := hB hnz
      omega
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    rw [show (n-1)+1=n by omega] at hz
    exact (coeff_map _ _ _).trans hz
  have hH : Short (red jH) := by
    simpa only [jH,map_sub,hrθ] using hP.sub hP.theta
  have short_num (i : ℕ) : Short (i : PowerSeries (ZMod p)) := by
    rw [← map_natCast (C (R := ZMod p))]
    exact short_C _
  have hR : Short (red jR) := by
    simpa only [jR,red,map_sub,map_mul,map_ofNat,map_X,Nat.cast_ofNat] using hP.sub ((short_num 1728).mul short_X)
  have hQ : Short (red jQ) := by
    simpa only [jQ,map_mul] using (hP.mul hH).mul hR
  have hN : Short (red jN) := by
    simpa only [jN,red,map_sub,map_add,map_mul,map_pow,map_ofNat,hrθ,pow_two,Nat.cast_ofNat] using
      (((short_num 7).mul hQ).sub ((((short_num 6).mul hP).mul hR).mul hH.theta)).sub
        ((((short_num 4).mul hR).add ((short_num 3).mul hP)).mul (hH.mul hH))
  obtain ⟨Bq,hBq⟩ := hQ
  obtain ⟨Bn,hBn⟩ := hN
  have hrel : (24 : PowerSeries (ZMod p)) * (red jQ * red (A (R := ℤ))) = red jN := by
    simpa only [red,map_mul,map_ofNat,mul_assoc] using congrArg red j_logderiv_polynomial_identity
  have hprod (n : ℕ) (hn : max Bq Bn < n) :
      coeff n (red jQ * red (A (R := ℤ))) = 0 := by
    have hh := congrArg (coeff n) hrel
    rw [hBn _ (by omega), ← map_ofNat (C (R := ZMod p)) 24, coeff_C_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mod24_ne_zero hp hp5)
  have hQ0 : coeff 0 (red jQ) = 1 := by
    change coeff 0 (PowerSeries.map _ jQ) = _
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, jQ_constantCoeff]
    exact map_one _
  obtain ⟨N,L,hL,hperiod⟩ := A000521Periodic.coeff_periodic (red jQ) (red (A (R := ℤ)))
    (max Bq Bn) (fun n hn => hBq n (by omega)) (hQ0 ▸ one_ne_zero) hprod
  apply sigma_one_not_eventually_periodic_prime hp N L hL
  intro n hn
  simpa only [red, coeff_map, A, coeff_mk, Int.coe_castRingHom, Int.cast_natCast] using hperiod n hn

theorem infinitely_many_coefficients_not_dvd_prime {p : ℕ} (hp : p.Prime) :
    Set.Infinite {n : ℕ | ¬ (p : ℤ) ∣ coeff (n+1) qj} := by
  by_cases h2 : p = 2
  · subst p
    exact A000521InfinitelyManyOdd.infinitely_many_odd_coefficients
  by_cases h3 : p = 3
  · subst p
    exact A000521InfinitelyManyMod3And5.infinitely_many_coefficients_not_dvd_three
  have ho := hp.odd_of_ne_two h2
  obtain ⟨a,ha⟩ := ho
  have hp2 := hp.two_le
  exact infinitely_many_coefficients_not_dvd_prime_ge_five hp (by omega)

#print axioms sigma_one_not_eventually_periodic_prime
#print axioms infinitely_many_coefficients_not_dvd_prime_ge_five
#print axioms infinitely_many_coefficients_not_dvd_prime
end A000521AllPrimes
