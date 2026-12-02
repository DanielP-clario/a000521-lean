import A000521KolbergMod25

/-! The modulo-seven case of MathOverflow 257886, part 1. -/

section
namespace A000521Mod7
open PowerSeries
open OMA.S_oeis_a000521 (D E4 E6Z qj)
open A000521TriangularConclude (eulerSeries signedTriangularZ)

noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 7))
noncomputable abbrev Δ := red (X * D)
noncomputable abbrev Q := red qj + X
noncomputable abbrev T := red signedTriangularZ

theorem corrected_qj_mul_delta : Q * Δ = X := by
  have he : red E6Z = 1 := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp [E6Z]
    · simp [E6Z, hn, show (504 : ZMod 7) = 0 by decide]
  have hc : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [D]
  have hj : qj * D = E4^3 := by
    rw [qj, mul_assoc, invOfUnit_mul _ _ (by simpa using hc), mul_one]
  have hm := congrArg red hj
  rw [map_mul, map_pow] at hm
  have h := congrArg red OMA.S_oeis_a000521.E4_cube_sub_E6Z_sq
  rw [map_sub, map_pow, map_pow, he, one_pow, map_mul, map_ofNat] at h
  have h1728 : (1728 : PowerSeries (ZMod 7)) = -1 := by
    rw [← map_ofNat (C (R := ZMod 7)) 1728, show (1728 : ZMod 7) = -1 by decide,
      map_neg, map_one]
  rw [h1728, ← hm] at h
  change red qj * red D - 1 = -1 * Δ at h
  change (red qj + X) * Δ = X
  have hd : Δ = X * red D := by
    change red (X * D) = _
    rw [map_mul, map_X]
  rw [hd] at h ⊢
  linear_combination X * h

theorem delta_triangular_product : Δ = X * T * expand 7 (by decide) T := by
  have hD : D = (pentagonalSeries ℤ)^24 :=
    A000521TriangularConclude.denom_eq_pentagonalSeries_pow_mod25_bridge
  have hT : signedTriangularZ = (pentagonalSeries ℤ)^3 := by
    rw [← A000521TriangularConclude.jacobiCubicIntegral,
      ← A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries,
      A000521TriangularConclude.euler_pow (by decide : 0 < 1)]
  have he : expand 7 (by decide) T = T^7 := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    have idF : frobenius (ZMod 7) 7 = RingHom.id _ := by
      ext x
      exact ZMod.pow_card x
    have h := MvPowerSeries.map_frobenius_expand 7 (by decide) (f := T)
    rw [idF, MvPowerSeries.map_id] at h
    exact h
  rw [he]
  change red (X * D) = X * red signedTriangularZ * (red signedTriangularZ)^7
  rw [map_mul, map_X, hD, hT, map_pow, map_pow]
  ring

private theorem tri_index {a : ℕ} (h : coeff a T ≠ 0) :
    ∃ k : ℕ, A000521TwoSquareCount.tri k = a := by
  classical
  by_contra hn
  apply h
  simp [signedTriangularZ, hn]

theorem delta_support_norm {n : ℕ} (h : coeff n Δ ≠ 0) :
    ∃ x y : ℕ, 8*n = x^2 + 7*y^2 := by
  cases n with
  | zero =>
      rw [delta_triangular_product, mul_assoc] at h
      exact False.elim (h (by simp [coeff_zero_eq_constantCoeff]))
  | succ n =>
      rw [delta_triangular_product, mul_assoc, ← pow_one (X : PowerSeries (ZMod 7)),
        coeff_X_pow_mul, coeff_mul] at h
      obtain ⟨p, hp, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h₁ : coeff p.1 T ≠ 0 := left_ne_zero_of_mul hnz
      have h₂ : coeff p.2 (expand 7 (by decide) T) ≠ 0 := right_ne_zero_of_mul hnz
      have hd : 7 ∣ p.2 := by
        by_contra hd
        exact h₂ (coeff_expand_of_not_dvd _ _ _ hd)
      rw [coeff_expand, if_pos hd] at h₂
      obtain ⟨a, ha⟩ := tri_index h₁
      obtain ⟨b, hb⟩ := tri_index h₂
      refine ⟨2*a+1, 2*b+1, ?_⟩
      unfold A000521TwoSquareCount.tri at ha hb
      have ht (k : ℕ) : 2 * (k*(k+1)/2) = k*(k+1) := by
        have h : 2 ∣ k*(k+1) := by
          by_cases he : 2 ∣ k
          · exact dvd_mul_of_dvd_left he _
          · exact dvd_mul_of_dvd_right (by omega : 2 ∣ k+1) _
        exact Nat.mul_div_cancel' h
      have hpa : 2*p.1 = a*(a+1) := ha ▸ ht a
      have hpb : 2*(p.2/7) = b*(b+1) := hb ▸ ht b
      have hp7 : 7*(p.2/7) = p.2 := Nat.mul_div_cancel' hd
      calc
        8 * n.succ = 8 * (p.1 + p.2 + 1) := by rw [hp']
        _ = 4*(2*p.1) + 28*(2*(p.2/7)) + 8 := by omega
        _ = (2*a+1)^2 + 7*(2*b+1)^2 := by rw [hpa, hpb]; ring

#print axioms corrected_qj_mul_delta
#print axioms delta_triangular_product
#print axioms delta_support_norm
end A000521Mod7
end

open PowerSeries in
theorem infinite_support_of_zero_blocks
    {K : Type*} [Field K] (Q S : PowerSeries K) (hprod : Q * S = 1)
    (hQ0 : coeff 0 Q ≠ 0) (hS1 : coeff 1 S ≠ 0)
    (hgap : ∀ B : ℕ, ∃ M : ℕ, 1 ≤ M ∧ ∀ j < B, coeff (M+j) S = 0) :
    Set.Infinite {n : ℕ | coeff n Q ≠ 0} := by
  classical
  intro hfin
  let U := hfin.toFinset
  have hmem (i : ℕ) : i ∈ U ↔ coeff i Q ≠ 0 := hfin.mem_toFinset
  let B := U.max' ⟨0, (hmem 0).2 hQ0⟩
  have hBmem : B ∈ U := Finset.max'_mem _ _
  have hQtop : coeff B Q ≠ 0 := (hmem B).1 hBmem
  have hQtail (i : ℕ) (hi : B < i) : coeff i Q = 0 := by
    by_contra hn
    have := Finset.le_max' _ _ ((hmem i).2 hn)
    omega
  have hstep (m : ℕ) (hm : 1 ≤ m)
      (hz : ∀ j, m < j → j ≤ m+B → coeff j S = 0) :
      coeff m S = 0 := by
    have hh := congrArg (coeff (m+B)) hprod
    rw [coeff_mul, coeff_one, if_neg (by omega)] at hh
    rw [Finset.sum_eq_single (B,m)] at hh
    · exact (mul_eq_zero.mp hh).resolve_left hQtop
    · intro p hp hne
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hi : B < p.1
      · rw [hQtail _ hi, zero_mul]
      · have hk : p.1 < B := by
          by_contra h'
          have he : p.1 = B := by omega
          apply hne
          exact Prod.ext he (by omega)
        rw [hz _ (by omega) (by omega), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp [Nat.add_comm])))
  by_cases hb : B = 0
  · exact hS1 (hstep 1 le_rfl (fun j hj hk => (by omega : False).elim))
  obtain ⟨M, hM, hzero⟩ := hgap B
  have hz (t : ℕ) (ht : t < M) :
      ∀ j, M-t ≤ j → j < M+B → coeff j S = 0 := by
    induction t with
    | zero =>
      intro j hj hj'
      simpa only [show M+(j-M) = j by omega]
        using hzero (j-M) (by omega)
    | succ t ih =>
      intro j hj hj'
      by_cases he : j = M-(t+1)
      · apply hstep j (by omega)
        intro k hk hk'
        exact ih (by omega) k (by omega) (by omega)
      · exact ih (by omega) j (by omega) hj'
  exact hS1 (hz (M-1) (by omega) 1 (by omega) (by omega))

namespace ModSevenGaps

private theorem nonsquare_neg_seven {p : ℕ} (hp : p.Prime) (hr : p % 28 = 3) :
    ¬ IsSquare (-7 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h4 : p % 4 = 3 := by omega
  have h7 : p % 7 = 3 := by omega
  have hp7 : p ≠ 7 := by omega
  have hcast : (p : ZMod 7) = 3 := (ZMod.natCast_eq_natCast_iff' p 3 7).mpr h7
  have hs : IsSquare (7 : ZMod p) := by
    by_contra hn
    have H := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (p := 7) (q := p) (by decide) h4 hp7.symm).2 hn
    rw [hcast] at H
    exact (by decide : ¬ IsSquare (3 : ZMod 7)) H
  have hn : (7 : ZMod p) ≠ 0 := by
    change ((7 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp7 ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd |>.resolve_left hp.ne_one)
  intro hneg
  have hh := hneg.div hs
  have hdiv : (-7 : ZMod p) / 7 = -1 := by rw [neg_div, div_self hn]
  rw [hdiv] at hh
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hh) h4

theorem square_dvd_of_norm {p n x y : ℕ} (hp : p.Prime) (hr : p % 28 = 3)
    (h : 8*n = x^2 + 7*y^2) (hd : p ∣ n) : p^2 ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := (ZMod.natCast_eq_zero_iff n p).mpr hd
  have he := congrArg (fun t : ℕ => (t : ZMod p)) h
  push_cast at he
  rw [hn, mul_zero] at he
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    apply nonsquare_neg_seven hp hr
    refine ⟨(x : ZMod p)/(y : ZMod p), ?_⟩
    rw [← pow_two]
    field_simp
    linear_combination he
  have hx : (x : ZMod p) = 0 := by
    simpa [hy] using he.symm
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff x p).mp hx
  obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff y p).mp hy
  have hD : p^2 ∣ 8*n := by
    use a^2+7*b^2
    rw [h, ha, hb]
    ring
  have hcop : (p^2).Coprime 8 := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd8
    have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by simpa using hd8)
    have h2 := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  exact hcop.dvd_of_dvd_mul_left hD

theorem intervals_avoid_norm (B : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ j < B, ¬ ∃ x y : ℕ, 8*(M+1+j) = x^2 + 7*y^2 := by
  have aux (b : ℕ) : ∃ d r : ℕ, 0 < d ∧
      ∀ m : ℕ, m ≡ r [MOD d] → ∀ j < b, ¬ ∃ x y : ℕ, 8*(m+1+j) = x^2 + 7*y^2 := by
    induction b with
    | zero => exact ⟨1, 0, by decide, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ b ih =>
      obtain ⟨d,r,hd,ih⟩ := ih
      obtain ⟨p,hpgt,hp,hr⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (d+b+1) (q := 28) (a := 3)
          (by decide) (by decide)
      have hr' : p % 28 = 3 := hr
      have hcop : d.Coprime (p^2) := by
        apply Nat.Coprime.pow_right
        exact (hp.coprime_iff_not_dvd.mpr (fun h => by
          have := Nat.le_of_dvd hd h
          omega)).symm
      let S := Nat.chineseRemainder hcop r (p-(b+1))
      refine ⟨d*p^2, S, Nat.mul_pos hd (pow_pos hp.pos _), ?_⟩
      intro m hm j hj
      by_cases hj' : j < b
      · exact ih m ((hm.of_dvd (dvd_mul_right d _)).trans S.prop.1) j hj'
      · have he : j = b := by omega
        subst j
        have hmp := (hm.of_dvd (dvd_mul_left (p^2) d)).trans S.prop.2
        have hc : m+1+b ≡ p [MOD p^2] := by
          convert hmp.add_right (b+1) using 1 <;> omega
        have hd₁ : p ∣ m+1+b := (hc.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).2 (dvd_refl _)
        have hd₂ : ¬ p^2 ∣ m+1+b := by
          intro h
          have hh := (hc.dvd_iff (dvd_refl _)).1 h
          have hh' := Nat.le_of_dvd hp.pos hh
          nlinarith [hp.two_le]
        rintro ⟨x,y,h⟩
        exact hd₂ (square_dvd_of_norm hp hr' h hd₁)
  obtain ⟨d,r,hd,h⟩ := aux B
  refine ⟨r+d, by omega, h _ ?_⟩
  change (r+d)%d = r%d
  rw [Nat.add_mod_right]
end ModSevenGaps

section
namespace A000521Mod7
open PowerSeries
open OMA.S_oeis_a000521 (D qj)

private theorem delta_eq_X_mul : Δ = X * red D := by
  change red (X * D) = _
  rw [map_mul,map_X]

private theorem corrected_qj_mul_d : Q * red D = 1 := by
  ext n
  have hh := congrArg (coeff (n+1)) corrected_qj_mul_delta
  have hs := coeff_X_pow_mul (Q * red D) 1 n
  simp only [pow_one] at hs
  rw [delta_eq_X_mul, mul_left_comm Q X, hs, coeff_X] at hh
  simpa [coeff_one] using hh

private theorem denom_zero : coeff 0 (red D) = 1 := by
  rw [coeff_map]
  have h : coeff 0 D = 1 := by simp [D]
  simp [h]

private theorem denom_one : coeff 1 (red D) = 4 := by
  rw [coeff_map]
  have hD1 : coeff 1 D = -24 := by
    rw [D, coeff_mk, Finset.prod_range_one, coeff_one_pow]
    norm_num [coeff_X, coeff_one]
  rw [hD1]
  decide

private theorem Q_zero_ne_zero : coeff 0 Q ≠ 0 := by
  have h := congrArg (coeff 0) corrected_qj_mul_d
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply Q,
    ← coeff_zero_eq_constantCoeff_apply (red D), denom_zero, mul_one, coeff_one] at h
  intro hz
  rw [hz, if_pos rfl] at h
  exact (by decide : (0 : ZMod 7) ≠ 1) h

theorem infinitely_many_coefficients_not_dvd_seven :
    Set.Infinite {n : ℕ | ¬ (7 : ℤ) ∣ coeff (n+1) qj} := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hInf : Set.Infinite {n : ℕ | coeff n Q ≠ 0} :=
    infinite_support_of_zero_blocks (K := ZMod 7) Q (red D) corrected_qj_mul_d Q_zero_ne_zero
      (by rw [denom_one]; decide)
      (fun B => by
        obtain ⟨M,hM,h⟩ := ModSevenGaps.intervals_avoid_norm B
        refine ⟨M,hM,fun j hj => ?_⟩
        by_contra hn
        have hshift := coeff_X_pow_mul (red D) 1 (M+j)
        simp only [pow_one] at hshift
        have hd : coeff (M+1+j) Δ ≠ 0 := by
          rw [delta_eq_X_mul, show M+1+j = (M+j)+1 by omega, hshift]
          exact hn
        exact h j hj (delta_support_norm hd))
  intro hfin
  apply hInf
  apply (((hfin.image fun n => n+1).insert 0).insert 1).subset
  intro i hi
  by_cases h1 : i = 1
  · exact h1 ▸ Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  by_cases h0 : i = 0
  · exact h0 ▸ Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  refine ⟨i-1, ?_, show i-1+1 = i by omega⟩
  have he : i-1+1 = i := by omega
  change ¬ (7 : ℤ) ∣ coeff (i-1+1) qj
  rw [he]
  intro hdiv
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff i qj) 7).2 hdiv
  apply hi
  simp [Q, coeff_X, h1, hz]

#print axioms infinitely_many_coefficients_not_dvd_seven
end A000521Mod7
end
