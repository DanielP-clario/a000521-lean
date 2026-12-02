import A000521AllPrimes


/-!
# Coefficients of the modular j-invariant modulo a prime

Source: https://mathoverflow.net/questions/257886
Credit: @neoKMS0

The source asks whether the count of coefficients nonzero modulo `p` tends to
infinity for every prime. It gives the linear lower bound as a conjecture at
`p = 2`. Voloch explains in the discussion that his transcendence result
implies the divergence claim.

The power series definitions follow @Dugongue's `statements/oeis-a000521.lean`.
-/

namespace OMA.S_mo_257886

open Filter PowerSeries
open scoped BigOperators

/-- The coefficientwise product `D = ∏_{k ≥ 1} (1 - q^k)^24`. -/
noncomputable def normalizedDiscriminant : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    coeff n (∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24)

/-- The Eisenstein series `E₄ = 1 + 240 ∑_{n ≥ 1} σ₃(n) q^n`. -/
noncomputable def eisenstein4 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- The series `q j(q) = E₄³ / D`, where `D` has constant coefficient `1`. -/
noncomputable def shiftedJ : PowerSeries ℤ :=
  eisenstein4 ^ 3 * invOfUnit normalizedDiscriminant 1

/-- The coefficient at index `i` in `q j(q)` is at exponent `i - 1` in `j(q)`. -/
noncomputable def coefficientCount (p : ℕ) (x : ℝ) : ℕ :=
  {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ}.ncard

end OMA.S_mo_257886

open Filter PowerSeries

namespace OMA.S_mo_257886
theorem shiftedJ_eq_a000521 : shiftedJ = OMA.S_oeis_a000521.qj := rfl

theorem count_tendsto_of_infinite (p : ℕ)
    (h : Set.Infinite {n : ℕ | ¬ (p : ℤ) ∣ coeff (n + 1) shiftedJ}) :
    Tendsto (coefficientCount p) atTop atTop := by
  classical
  apply Filter.tendsto_atTop.mpr
  intro k
  obtain ⟨s, hs, hc⟩ := h.exists_subset_card_eq k
  filter_upwards [eventually_ge_atTop ((s.sup id : ℕ) : ℝ)] with x hx
  let T : Set ℕ := {i | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ}
  have hT : T.Finite := by
    obtain ⟨m, hm⟩ := exists_nat_ge (x + 1)
    refine (Finset.range (m+1)).finite_toSet.subset ?_
    intro i hi
    have hi' : (i : ℝ) - 1 ≤ x := hi.1
    have hle : (i : ℝ) ≤ m := by linarith
    have hin : i ≤ m := by exact_mod_cast hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hin)
  calc
    k = (s : Set ℕ).ncard := by simp [hc]
    _ ≤ T.ncard := Set.ncard_le_ncard_of_injOn (fun i => i + 1) (by
      intro i hi
      have hh : i ≤ s.sup id := Finset.le_sup (f := id) hi
      have hh' : (i : ℝ) ≤ (s.sup id : ℕ) := by exact_mod_cast hh
      refine ⟨?_, hs hi⟩
      push_cast
      linarith) (by
        intro a _ b _ hab
        exact Nat.add_right_cancel (show a + 1 = b + 1 from hab)) hT
    _ = coefficientCount p x := rfl


theorem all_prime_counts_tendsto : ∀ p : ℕ, p.Prime → Tendsto (coefficientCount p) atTop atTop := by
  intro p hp
  apply count_tendsto_of_infinite
  rw [shiftedJ_eq_a000521]
  exact A000521AllPrimes.infinitely_many_coefficients_not_dvd_prime hp

#print axioms all_prime_counts_tendsto
end OMA.S_mo_257886
