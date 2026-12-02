import A000521MO257886

open Filter PowerSeries
open scoped Topology

set_option warningAsError true

namespace OMA.A000521Mod2Reduction
open OMA.S_oeis_a000521 (qj)
open OMA.S_mo_257886 (coefficientCount shiftedJ_eq_a000521)
open A000521CorrectionMod2 (R2 psi2)
open A000521InfinitelyManyOdd (Q T product_eq)

noncomputable def A2 : R2 := invOfUnit psi2 1

lemma constantCoeff_psi2 : constantCoeff psi2 = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, psi2, coeff_mk, if_pos]
  exact ⟨0, rfl⟩

lemma A2_mul_psi2 : A2 * psi2 = 1 :=
  invOfUnit_mul _ _ (by simpa using constantCoeff_psi2)

lemma Q_eq_expand_A2 : Q = expand 8 (by decide) A2 := by
  have h : expand 8 (by decide) A2 * T = 1 := by
    change expand 8 (by decide) A2 * expand 8 (by decide) psi2 = 1
    rw [← map_mul, A2_mul_psi2, map_one]
  calc
    Q = Q * (expand 8 (by decide) A2 * T) := by rw [h, mul_one]
    _ = (Q * T) * expand 8 (by decide) A2 := by ring
    _ = expand 8 (by decide) A2 := by rw [product_eq, one_mul]

lemma not_two_dvd_coeff_iff (i : ℕ) :
    ¬ (2 : ℤ) ∣ coeff i qj ↔ 8 ∣ i ∧ coeff (i / 8) A2 = 1 := by
  have hc : coeff i Q = ((coeff i qj : ℤ) : ZMod 2) := coeff_map _ _ _
  change ¬ ((2 : ℕ) : ℤ) ∣ coeff i qj ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (coeff i qj) 2, ← hc]
  have hbit : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  refine (hbit (coeff i Q)).trans ?_
  rw [Q_eq_expand_A2, coeff_expand]
  by_cases hi : 8 ∣ i <;> simp [hi]

noncomputable def oddColoredPartitionCount (N : ℕ) : ℕ :=
  {m : ℕ | m ≤ N ∧ coeff m A2 = 1}.ncard

lemma coefficientCount_two_eq (x : ℝ) :
    coefficientCount 2 x =
      {m : ℕ | (8 : ℝ) * (m : ℝ) ≤ x + 1 ∧ coeff m A2 = 1}.ncard := by
  unfold coefficientCount
  rw [shiftedJ_eq_a000521]
  let S : Set ℕ := {m : ℕ | (8 : ℝ) * (m : ℝ) ≤ x + 1 ∧ coeff m A2 = 1}
  have himg : (fun m : ℕ => 8*m) '' S =
      {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (2 : ℤ) ∣ coeff i qj} := by
    ext i
    constructor
    · rintro ⟨m, ⟨hm, ha⟩, rfl⟩
      change ((8*m : ℕ) : ℝ) - 1 ≤ x ∧ ¬ (2 : ℤ) ∣ coeff (8*m) qj
      rw [not_two_dvd_coeff_iff]
      refine ⟨?_, dvd_mul_right 8 m, ?_⟩
      · push_cast
        linarith
      · simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] using ha
    · intro hi
      obtain ⟨hb, ha⟩ := hi
      obtain ⟨⟨m, rfl⟩, h⟩ := (not_two_dvd_coeff_iff i).mp ha
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · push_cast at hb
        linarith
      · simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] using h
  change {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (2 : ℤ) ∣ coeff i qj}.ncard = S.ncard
  rw [← himg]
  exact Set.ncard_image_of_injective S (by intro a b h; change 8*a = 8*b at h; omega)

lemma coefficientCount_two_floor (x : ℝ) (hx : -1 ≤ x) :
    coefficientCount 2 x = oddColoredPartitionCount ⌊(x+1)/8⌋₊ := by
  rw [coefficientCount_two_eq, oddColoredPartitionCount]
  congr 1
  ext m
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.le_floor_iff (by linarith : 0 ≤ (x+1)/8)]
  constructor
  · rintro ⟨hm,hc⟩
    exact ⟨by linarith, hc⟩
  · rintro ⟨hm,hc⟩
    exact ⟨by linarith, hc⟩

theorem linear_lower_bound_iff_colored_partitions :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ≤ (coefficientCount 2 x : ℝ)) ↔
      (∃ c' : ℝ, 0 < c' ∧ ∀ᶠ N : ℕ in atTop, c' * (N : ℝ) ≤ (oddColoredPartitionCount N : ℝ)) := by
  constructor
  · rintro ⟨c, hc, hx⟩
    refine ⟨4 * c, by positivity, ?_⟩
    rw [eventually_atTop] at hx ⊢
    obtain ⟨X₀,hX₀⟩ := hx
    refine ⟨max 1 ⌈X₀⌉₊, fun N hN => ?_⟩
    have hcN : X₀ ≤ (N : ℝ) := Nat.le_of_ceil_le (le_trans (le_max_right _ _) hN)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hb := hX₀ (8 * (N : ℝ) - 1) (by linarith)
    rw [coefficientCount_two_floor _ (by linarith), sub_add_cancel,
      show 8 * (N : ℝ) / 8 = (N : ℝ) by ring, Nat.floor_natCast] at hb
    exact le_trans (by nlinarith) hb
  · rintro ⟨c, hc, hN⟩
    refine ⟨c / 16, by positivity, ?_⟩
    rw [eventually_atTop] at hN ⊢
    obtain ⟨N₀,hN₀⟩ := hN
    refine ⟨max 16 (8 * (N₀ : ℝ)), fun x hx => ?_⟩
    have hx16 : (16 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hxN : 8 * (N₀ : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    let N := ⌊(x+1)/8⌋₊
    have hn : N₀ ≤ N := by
      exact (Nat.le_floor_iff (by linarith : 0 ≤ (x+1)/8)).mpr (by linarith)
    have hfl : (x+1)/8 - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have hb := hN₀ N hn
    rw [coefficientCount_two_floor _ (by linarith)]
    exact le_trans (by nlinarith) hb

#print axioms coefficientCount_two_eq
#print axioms linear_lower_bound_iff_colored_partitions


/-- The integral generating series for 3-colored partitions. -/
noncomputable def coloredPartitions : PowerSeries ℤ :=
  invOfUnit ((pentagonalSeries ℤ)^3) 1

theorem coloredPartitions_map : PowerSeries.map (Int.castRingHom (ZMod 2)) coloredPartitions = A2 := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hF : f (pentagonalSeries ℤ) = pentagonalSeries (ZMod 2) := by
    ext n
    change coeff n (PowerSeries.map _ (pentagonalSeries ℤ)) = _
    rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hn
      simp [Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  have hpsi : f ((pentagonalSeries ℤ)^3) = psi2 := by
    change PowerSeries.map _ (_^3) = _
    rw [map_pow, hF, A000521TriangularConclude.jacobiMod2]
    change (pentagonalSeries (ZMod 2))^3 = A000521TriangularConclude.eulerSeries 1 3
    rw [← A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries,
      A000521TriangularConclude.euler_pow (by decide : 0 < 1)]
  have hF0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    have hz : pentagonal 0 = 0 := by decide
    rw [← coeff_zero_eq_constantCoeff_apply, ← hz, coeff_pentagonalSeries_pentagonal]
    simp
  have hI : coloredPartitions * (pentagonalSeries ℤ)^3 = 1 := by
    apply invOfUnit_mul
    simp [hF0]
  have hM : f coloredPartitions * psi2 = 1 := by
    rw [← hpsi, ← map_mul, hI, map_one]
  calc
    _ = f coloredPartitions * (A2 * psi2) := by rw [A2_mul_psi2, mul_one]
    _ = A2 * (f coloredPartitions * psi2) := by ring
    _ = _ := by rw [hM, mul_one]

#print axioms coloredPartitions_map

end OMA.A000521Mod2Reduction
