import A000521KolbergMod25

/-! Small prime cases via triangular and pentagonal series. -/

set_option warningAsError true

namespace A000521InfinitelyManyOdd

open PowerSeries A000521Mod32 A000521CorrectionMod2

noncomputable abbrev Q : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) qj

noncomputable abbrev T : PowerSeries (ZMod 2) := expand 8 (by decide) psi2

theorem product_eq : Q * T = 1 := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hD0 : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk, Finset.prod_range_zero]
    simp
  have hD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ _ (by simpa using hD0)
  have he : f E4 = 1 := by
    ext n
    change coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) E4) = _
    rw [coeff_map, E4, coeff_mk, coeff_one]
    by_cases hn : n = 0
    · simp [hn]
    · have h240 : (240 : ZMod 2) = 0 := by decide
      simp [hn, h240]
  have hT : T = f D := by
    change expand 8 (by decide) psi2 = PowerSeries.map (Int.castRingHom (ZMod 2)) D
    rw [denom_map_mod2, full2_expand_eight, A000521TriangularConclude.jacobiMod2]
  change f qj * T = 1
  rw [hT, qj, map_mul, map_pow, he, one_pow, one_mul, ← map_mul, mul_comm, hD, map_one]

private theorem coeff_T (n : ℕ) :
    coeff n T = @ite (ZMod 2) (∃ k : ℕ, n = 4 * (k * (k + 1))) (Classical.propDecidable _) 1 0 := by
  classical
  unfold T
  rw [coeff_expand]
  by_cases hn : 8 ∣ n
  · rw [if_pos hn, psi2, coeff_mk]
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpar := (Nat.even_mul_succ_self k).two_dvd
      calc
        n = 8 * (n / 8) := (Nat.mul_div_cancel' hn).symm
        _ = 8 * (k * (k + 1) / 2) := by rw [hk]
        _ = 4 * (k * (k + 1)) := by
          calc
            _ = 4 * (2 * (k * (k + 1) / 2)) := by ring
            _ = _ := by rw [Nat.mul_div_cancel' hpar]
    · rintro ⟨k, hk⟩
      exact ⟨k, by omega⟩
  · rw [if_neg hn, if_neg]
    rintro ⟨k, hk⟩
    have hpar := (Nat.even_mul_succ_self k).two_dvd
    omega

theorem infinitely_many_odd_coefficients :
    Set.Infinite {n : ℕ | ¬ (2 : ℤ) ∣ coeff (n + 1) qj} := by
  classical
  intro hfin
  have hf : ({n : ℕ | ¬ (2 : ℤ) ∣ coeff (n + 1) qj} : Set ℕ).Finite := hfin
  let B := hf.toFinset.sup id
  let k := B + 2
  let N := 4 * (k * (k + 1))
  have hN : N ≠ 0 := by dsimp [N, k]; positivity
  have h0 : coeff 0 Q = 1 := by
    have h := congrArg (coeff 0) product_eq
    rw [coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_T, if_pos (show ∃ r : ℕ, 0 = 4 * (r * (r + 1)) from ⟨0, rfl⟩), mul_one, coeff_one, if_pos rfl] at h
    exact h
  have hid := congrArg (coeff N) product_eq
  rw [coeff_mul, coeff_one, if_neg hN] at hid
  let S := Finset.HasAntidiagonal.antidiagonal N
  have hsum : (∑ p ∈ S, coeff p.1 Q * coeff p.2 T) = 1 := by
    rw [Finset.sum_eq_single (0, N)]
    · rw [h0, coeff_T, if_pos (show ∃ r : ℕ, N = 4 * (r * (r + 1)) from ⟨k, rfl⟩), one_mul]
    · intro p hp hpne
      have hpN := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : 0 < p.1 := by
        by_contra hn
        apply hpne
        exact Prod.ext (by omega) (by omega)
      by_cases hl : B + 1 < p.1
      · have hd : (2 : ℤ) ∣ coeff (p.1 - 1 + 1) qj := by
          by_contra hnd
          have hm := hf.mem_toFinset.mpr hnd
          have hle : p.1 - 1 ≤ B := Finset.le_sup (f := id) hm
          omega
        have hcast : ((coeff p.1 qj : ℤ) : ZMod 2) = 0 := by
          simpa only [show p.1 - 1 + 1 = p.1 by omega] using
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
        rw [show coeff p.1 Q = ((coeff p.1 qj : ℤ) : ZMod 2) from coeff_map _ _ _, hcast, zero_mul]
      · rw [coeff_T, if_neg, mul_zero]
        rintro ⟨r, hr⟩
        by_cases hkr : k ≤ r
        · have hh := Nat.mul_le_mul hkr (show k + 1 ≤ r + 1 by omega)
          dsimp [N] at hpN
          omega
        · have hlr : r + 1 ≤ k := by omega
          have hh := Nat.mul_le_mul (show r ≤ k - 1 by omega) hlr
          have hprev : 4 * (k * (k + 1)) = 4 * ((k - 1) * k) + 8 * k := by
            dsimp [k]
            ring
          dsimp [N] at hpN
          have hkB : B + 1 < 8 * k := by dsimp [k]; omega
          omega
    · intro hn
      exfalso
      exact hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))
  change (∑ p ∈ S, coeff p.1 Q * coeff p.2 T) = 0 at hid
  exact one_ne_zero (hsum.symm.trans hid)

end A000521InfinitelyManyOdd

#print axioms A000521InfinitelyManyOdd.infinitely_many_odd_coefficients

namespace A000521PentagonalGap
open PowerSeries

private theorem left_gap {k : ℕ} (hk : 0 < k) {r : ℤ}
    (hr : pentagonal r < pentagonal (k : ℤ)) :
    pentagonal r + k ≤ pentagonal (k : ℤ) := by
  have hc : (0 : ℤ) < k := by exact_mod_cast hk
  have hm : pentagonal (-((k : ℤ) - 1)) + k ≤ pentagonal (k : ℤ) := by
    have h1 := two_mul_natCast_pentagonal_neg ((k : ℤ) - 1)
    have h2 := two_mul_natCast_pentagonal (k : ℤ)
    have h : (pentagonal (-((k : ℤ) - 1)) : ℤ) + k ≤
        (pentagonal (k : ℤ) : ℤ) := by nlinarith
    exact_mod_cast h
  by_cases h : 0 ≤ r
  · have hrk : r ≤ (k : ℤ) - 1 := by
      by_contra! hbad
      have hh := pentagonal_strictMonoOn.monotoneOn
        (show (k : ℤ) ∈ Set.Ici 0 from hc.le)
        (show r ∈ Set.Ici 0 from h) (by omega : (k : ℤ) ≤ r)
      omega
    have hh := pentagonal_strictMonoOn.monotoneOn
      (show r ∈ Set.Ici 0 from h)
      (show (k : ℤ) - 1 ∈ Set.Ici 0 from by change 0 ≤ (k : ℤ) - 1; omega) hrk
    have hneg : pentagonal ((k : ℤ) - 1) ≤ pentagonal (-((k : ℤ) - 1)) := by
      rcases eq_or_lt_of_le (show 0 ≤ (k : ℤ) - 1 by omega) with he | hp
      · simp [← he]
      · exact (pentagonal_lt_pentagonal_neg hp).le
    omega
  · have hrk : -((k : ℤ) - 1) ≤ r := by
      by_contra! hbad
      have hh := pentagonal_strictAntiOn.antitoneOn
        (show r ∈ Set.Iic 0 from by exact le_of_lt (lt_of_not_ge h))
        (show -(k : ℤ) ∈ Set.Iic 0 from by change -(k : ℤ) ≤ 0; omega)
        (by omega : r ≤ -(k : ℤ))
      have hh' := pentagonal_lt_pentagonal_neg hc
      omega
    have hh := pentagonal_strictAntiOn.antitoneOn
      (show -((k : ℤ) - 1) ∈ Set.Iic 0 from by change -((k : ℤ) - 1) ≤ 0; omega)
      (show r ∈ Set.Iic 0 from by exact le_of_lt (lt_of_not_ge h)) hrk
    omega

private theorem p_sq_not_pentagonal {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k)
    (hpk : p < 12 * k - 2) :
    p ^ 2 * pentagonal (k : ℤ) ∉ Set.range pentagonal := by
  rintro ⟨r, hr⟩
  let M : ℤ := p * (6 * (k : ℤ) - 1)
  have hc : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hd : (0 : ℤ) < k := by exact_mod_cast hk
  have he : (p : ℤ) < 12 * (k : ℤ) - 2 := by omega
  have hM : 0 < M := mul_pos (by omega) (by omega)
  have hlt : (p : ℤ)^2 < 2 * M := by
    have := mul_pos (show (0 : ℤ) < p by omega) (sub_pos.mpr he)
    dsimp [M]
    nlinarith
  have hsq (x : ℤ) : (6*x-1)^2 = 24 * (pentagonal x : ℤ) + 1 := by
    nlinarith [two_mul_natCast_pentagonal x]
  have hcast : (pentagonal r : ℤ) = (p : ℤ)^2 * (pentagonal (k : ℤ) : ℤ) := by
    exact_mod_cast hr
  have hval : (6*r-1)^2 = M^2 - ((p : ℤ)^2 - 1) := by
    rw [hsq, hcast]
    have h := congrArg (fun z : ℤ => (p : ℤ)^2 * z) (hsq (k : ℤ))
    dsimp [M] at *
    nlinarith
  let u := |6*r-1|
  have hu : 0 ≤ u := abs_nonneg _
  have husq : u^2 = (6*r-1)^2 := sq_abs _
  by_cases h : u < M
  · have h' : u ≤ M-1 := by omega
    have hh := mul_nonneg (show 0 ≤ M-1-u by omega) (show 0 ≤ M-1+u by omega)
    nlinarith
  · have hh := mul_nonneg (show 0 ≤ u-M by omega) (show 0 ≤ u+M by omega)
    nlinarith

theorem infinite_support_of_expand_pentagonal
    {R : Type*} [CommRing R] [Nontrivial R]
    (Q : PowerSeries R) (hQ : coeff 0 Q = 1)
    {b p : ℕ} (hb : b ≠ 0) (hp : 2 ≤ p)
    (h : Q * expand (b * p^2) (by positivity) (pentagonalSeries R) =
      expand b hb (pentagonalSeries R)) :
    Set.Infinite {i : ℕ | coeff i Q ≠ 0} := by
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  let k := B + p + 1
  let a := b * p^2
  let N := a * pentagonal (k : ℤ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hk : 0 < k := by dsimp [k]; omega
  have hBk : B < k := by dsimp [k]; omega
  have hpk : p < 12*k-2 := by dsimp [k]; omega
  have hz : coeff N (expand b hb (pentagonalSeries R)) = 0 := by
    have he : N = b * (p^2 * pentagonal (k : ℤ)) := by simp [N, a, mul_assoc]
    rw [he, coeff_expand_mul]
    exact coeff_pentagonalSeries_eq_zero R (p_sq_not_pentagonal hp hk hpk)
  have hn : coeff N (expand a ha.ne' (pentagonalSeries R)) ≠ 0 := by
    change coeff (a * pentagonal (k : ℤ)) _ ≠ 0
    rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    exact ((isUnit_one.neg : IsUnit (-(1 : R))).pow _).ne_zero
  have ho : coeff N (Q * expand a ha.ne' (pentagonalSeries R)) =
      coeff N (expand a ha.ne' (pentagonalSeries R)) := by
    rw [coeff_mul, Finset.sum_eq_single (0,N)]
    · simp [hQ]
    · intro ij hij hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_contra hnz
      have hi : coeff ij.1 Q ≠ 0 := fun hh => hnz (by simp [hh])
      have hiB := hB hi
      change ij.1 ≤ B at hiB
      have hj : coeff ij.2 (expand a ha.ne' (pentagonalSeries R)) ≠ 0 :=
        fun hh => hnz (by simp [hh])
      have had : a ∣ ij.2 := by
        by_contra hh
        exact hj (coeff_expand_of_not_dvd a ha.ne' _ hh)
      obtain ⟨l,hl⟩ := had
      rw [hl, coeff_expand_mul] at hj
      obtain ⟨r,hr⟩ : l ∈ Set.range pentagonal := by
        by_contra hh
        exact hj (coeff_pentagonalSeries_eq_zero R hh)
      have hpos : 0 < ij.1 := by
        by_contra hh
        apply hne
        exact Prod.ext (by omega) (by omega)
      have hll : l < pentagonal (k : ℤ) := by
        by_contra! hh
        have hle := Nat.mul_le_mul_left a hh
        dsimp [N] at hs
        omega
      have hg := Nat.mul_le_mul_left a (left_gap hk (r := r) (by rwa [hr]))
      rw [hr, Nat.mul_add] at hg
      have hka : k ≤ a*k := by simpa using Nat.mul_le_mul_right k ha
      dsimp [N] at hs
      omega
    · simp
  exact hn (ho.symm.trans ((congrArg (coeff N) h).trans hz))

#print axioms infinite_support_of_expand_pentagonal
end A000521PentagonalGap
namespace A000521TriangularConclude
open PowerSeries

theorem denom_eq_pentagonalSeries_pow :
    A000521Mod32.D = (pentagonalSeries ℤ)^24 := by
  rw [← eulerSeries_one_one_eq_pentagonalSeries, euler_pow (by decide : 0 < 1)]
  ext n
  simp [A000521Mod32.D, eulerSeries, eulerTrunc]

end A000521TriangularConclude

namespace A000521InfinitelyManyMod3And5
open PowerSeries A000521Mod32

private theorem expand_prime_power {p : ℕ} [Fact p.Prime] (F : PowerSeries (ZMod p))
    (e : ℕ) :
    expand (p^e) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) F = F^(p^e) := by
  have hid : iterateFrobenius (ZMod p) p e = RingHom.id _ := by
    ext x
    exact ZMod.pow_card_pow x
  have h := MvPowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero F e
  rw [hid, MvPowerSeries.map_id] at h
  exact h

private theorem infinite_of_prime_power {p : ℕ} [Fact p.Prime] (e : ℕ)
    (h240 : (240 : ZMod p) = 0) (hexp : 24 + p^e = p^(e+2)) :
    Set.Infinite {n : ℕ | ¬ (p : ℤ) ∣ coeff (n + 1) qj} := by
  let f := PowerSeries.map (Int.castRingHom (ZMod p))
  let Q := f qj
  let F := pentagonalSeries (ZMod p)
  have hD0 : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk, Finset.prod_range_zero]
    simp
  have hD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ _ (by simpa using hD0)
  have he : f E4 = 1 := by
    ext n
    change coeff n (PowerSeries.map (Int.castRingHom (ZMod p)) E4) = _
    rw [coeff_map, E4, coeff_mk, coeff_one]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, h240]
  have hmap (S : PowerSeries ℤ) (n : ℕ) :
      coeff n (f S) = ((coeff n S : ℤ) : ZMod p) := coeff_map _ _ _
  have hFmap : f (pentagonalSeries ℤ) = F := by
    ext n
    rw [hmap]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hn
      simp [F, Int.coe_negOnePow]
    · simp [F, coeff_pentagonalSeries_eq_zero _ hn]
  have hFD : f D = F^24 := by
    rw [A000521TriangularConclude.denom_eq_pentagonalSeries_pow, map_pow, hFmap]
  have hprod : Q * F^24 = 1 := by
    change f qj * F^24 = 1
    rw [← hFD, qj, map_mul, map_pow, he, one_pow, one_mul, ← map_mul, mul_comm, hD, map_one]
  have hF0 : coeff 0 F = 1 := by
    have hz : pentagonal 0 = 0 := by decide
    change coeff 0 (pentagonalSeries (ZMod p)) = 1
    rw [← hz, coeff_pentagonalSeries_pentagonal]
    simp
  have hQ0 : coeff 0 Q = 1 := by
    have hh := congrArg constantCoeff hprod
    rw [map_mul, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, hF0, one_pow, mul_one, map_one] at hh
    exact hh
  have hp := (Fact.out : p.Prime)
  have hb : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hbridge : Q * expand (p^e * p^2) (Nat.mul_ne_zero hb (pow_ne_zero _ hp.ne_zero)) F = expand (p^e) hb F := by
    have hleft : expand (p^e * p^2) (Nat.mul_ne_zero hb (pow_ne_zero _ hp.ne_zero)) F =
        F^(p^e * p^2) := by
      simpa only [pow_add] using expand_prime_power F (e+2)
    have hsum : p^e * p^2 = 24 + p^e := by rw [hexp, pow_add]
    rw [hleft, expand_prime_power, hsum, pow_add, ← mul_assoc, hprod, one_mul]
  have hInf := A000521PentagonalGap.infinite_support_of_expand_pentagonal
    Q hQ0 hb hp.two_le hbridge
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  apply hInf
  refine (Set.finite_Iic (B+1)).subset ?_
  intro n hn
  change n ≤ B+1
  by_contra! hlarge
  obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  have hi : ¬ (p : ℤ) ∣ coeff (i+1) qj := by
    intro hd
    apply hn
    change coeff (i+1) (f qj) = 0
    rw [hmap]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hle : i ≤ B := hB hi
  omega

theorem infinitely_many_coefficients_not_dvd_three :
    Set.Infinite {n : ℕ | ¬ (3 : ℤ) ∣ coeff (n + 1) qj} := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact infinite_of_prime_power (p := 3) 1 (by decide) (by decide)

theorem infinitely_many_coefficients_not_dvd_five :
    Set.Infinite {n : ℕ | ¬ (5 : ℤ) ∣ coeff (n + 1) qj} := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact infinite_of_prime_power (p := 5) 0 (by decide) (by decide)

#print axioms infinitely_many_coefficients_not_dvd_three
#print axioms infinitely_many_coefficients_not_dvd_five
end A000521InfinitelyManyMod3And5
