import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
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

open UpperHalfPlane ModularForm EisensteinSeries ArithmeticFunction

namespace OMA.S_oeis_a000521

theorem E4_analytic_coeff (n : ℕ) :
    (qExpansion 1 E₄).coeff n = ((PowerSeries.coeff (R := ℤ) n E4 : ℤ) : ℂ) := by
  rw [E_qExpansion_coeff (k:=4) (by norm_num) ⟨2,rfl⟩]
  have hB : bernoulli 4 = -1 / 30 := by decide +kernel
  by_cases hn : n=0
  · simp [hn, E4]
  · simp only [hn, if_false, E4, PowerSeries.coeff_mk]
    rw [hB]
    push_cast
    norm_num

#print axioms E4_analytic_coeff
end OMA.S_oeis_a000521
