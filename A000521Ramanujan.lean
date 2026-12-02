import A000521EulerLogDerivative
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open UpperHalfPlane hiding I
open Complex Real Function
open scoped Manifold Topology

set_option warningAsError true

theorem normalizedDeriv_eq_qParam_mul_deriv
    (F : ℍ → ℂ) (hper : Periodic (F ∘ ofComplex) 1) (hF : MDiff F) (z : ℍ) :
    Derivative.normalizedDerivOfComplex F z =
      Periodic.qParam 1 z * deriv (cuspFunction 1 F) (Periodic.qParam 1 z) := by
  let c : ℂ := 2 * ↑Real.pi * I
  have hc : c ≠ 0 := two_pi_I_ne_zero
  have hq : HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z * c) (z : ℂ) := by
    have hl : HasDerivAt (fun w : ℂ => c * w) c (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul c
    have he : Periodic.qParam 1 = fun w : ℂ => Complex.exp (c * w) := by
      funext w
      simp [Periodic.qParam, c]
    rw [he]
    exact hl.cexp
  have hf : DifferentiableAt ℂ (cuspFunction 1 F) (Periodic.qParam 1 z) :=
    hper.differentiableAt_cuspFunction one_ne_zero (UpperHalfPlane.mdifferentiableAt_iff.mp (hF z))
  have hcomp : cuspFunction 1 F ∘ Periodic.qParam 1 = F ∘ ofComplex :=
    funext fun w => Periodic.eq_cuspFunction one_ne_zero hper w
  have h := hf.hasDerivAt.comp (z : ℂ) hq
  rw [hcomp] at h
  rw [Derivative.normalizedDerivOfComplex, h.deriv]
  change c⁻¹ * (deriv (cuspFunction 1 F) (Periodic.qParam 1 z) * (Periodic.qParam 1 z * c)) = _
  field_simp

#print axioms normalizedDeriv_eq_qParam_mul_deriv

open Filter ModularForm EisensteinSeries Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology ArithmeticFunction.sigma

set_option maxHeartbeats 250000

namespace A000521Ramanujan

private lemma E2_periodic : Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 := by
  intro w
  have hq : Periodic.qParam 1 (w + 1) = Periodic.qParam 1 w := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw',
      ofComplex_apply_of_im_pos hw]
    rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    have he : Complex.exp (2 * ↑Real.pi * I * (w + 1)) =
        Complex.exp (2 * ↑Real.pi * I * w) := by simpa [Periodic.qParam] using hq
    simp only [he]
  · have hw' : (w + 1).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private theorem E2_cusp_analytic : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2

private theorem E2_cusp_one : cuspFunction 1 E2 0 = 1 := by
  let c (m : ℕ) : ℂ := if m = 0 then 1 else -24 * (σ 1 m : ℂ)
  have hs (τ : ℍ) : HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (E2 τ) := by
    simpa only [c, Periodic.qParam, Complex.ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have h := (hasFPowerSeriesOnBall_cuspFunction (h := 1) (c := c)
    one_pos E2_cusp_analytic hs).coeff_zero (fun _ => (1 : ℂ))
  simpa [FormalMultilinearSeries.ofScalars, c] using h.symm

noncomputable def ramanujanFourFn : ℍ → ℂ :=
  (3 : ℂ) • Derivative.serreDerivative 4 E₄ + (E₆ : ℍ → ℂ)

private theorem ramanujanFourFn_zeroAtInfty : IsZeroAtImInfty ramanujanFourFn := by
  let f4 := cuspFunction 1 E₄
  let f6 := cuspFunction 1 E₆
  let f2 := cuspFunction 1 E2
  let g : ℂ → ℂ := fun q => 3 * (q * deriv f4 q - (4 : ℂ) * 12⁻¹ * f2 q * f4 q) + f6 q
  have ha4 : AnalyticAt ℂ f4 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have ha6 : AnalyticAt ℂ f6 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have ha2 : AnalyticAt ℂ f2 0 := E2_cusp_analytic
  have hd4 : ContinuousAt (deriv f4) 0 := ha4.deriv.continuousAt
  have hg : ContinuousAt g 0 :=
    (continuousAt_const.mul ((continuousAt_id.mul hd4).sub
      ((continuousAt_const.mul ha2.continuousAt).mul ha4.continuousAt))).add ha6.continuousAt
  have h40 : f4 0 = 1 := by
    simpa [f4, qExpansion_coeff] using
      (E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩)
  have h60 : f6 0 = 1 := by
    simpa [f6, qExpansion_coeff] using
      (E_qExpansion_coeff_zero (k := 6) (by decide) ⟨3,rfl⟩)
  have hg0 : g 0 = 0 := by norm_num [g, h40, h60, show f2 0 = 1 from E2_cusp_one]
  have hEq : ramanujanFourFn = g ∘ fun z : ℍ => Periodic.qParam 1 z := by
    funext z
    have hper4 := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
    simp only [ramanujanFourFn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Derivative.serreDerivative_apply, normalizedDeriv_eq_qParam_mul_deriv _ hper4
        (ModularFormClass.holo E₄) z, g, f2, f4, f6]
    rw [UpperHalfPlane.eq_cuspFunction z one_ne_zero E2_periodic,
      SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₆ z one_mem_strictPeriods_SL one_ne_zero]
  show Tendsto ramanujanFourFn atImInfty (𝓝 0)
  rw [hEq, ← hg0]
  exact hg.tendsto.comp (qParam_tendsto_atImInfty one_pos)

private theorem ramanujanFourFn_slash (γ : SL(2, ℤ)) :
    ramanujanFourFn ∣[(6 : ℤ)] γ = ramanujanFourFn := by
  have h4gl := E₄.slash_action_eq' _ (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ,rfl⟩)
  have h6gl := E₆.slash_action_eq' _ (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ,rfl⟩)
  have h4 : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = E₄ := by
    rw [ModularForm.SL_slash]
    exact h4gl
  have h6 : (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] γ = E₆ := by
    rw [ModularForm.SL_slash]
    exact h6gl
  have hs : Derivative.serreDerivative 4 E₄ ∣[(6 : ℤ)] γ =
      Derivative.serreDerivative 4 E₄ :=
    Derivative.serreDerivative_slash_invariant (ModularFormClass.holo E₄) h4
  unfold ramanujanFourFn
  rw [SlashAction.add_slash, ModularForm.SL_smul_slash, hs, h6]

noncomputable def ramanujanFourCusp : CuspForm 𝒮ℒ 6 where
  toFun := ramanujanFourFn
  slash_action_eq' γ hγ := by
    obtain ⟨γ,rfl⟩ := hγ
    change ramanujanFourFn ∣[(6 : ℤ)] γ = ramanujanFourFn
    exact ramanujanFourFn_slash γ
  holo' := by
    have hs : MDiff (fun z : ℍ => (3 : ℂ) * Derivative.serreDerivative 4 E₄ z) :=
      MDifferentiable.mul mdifferentiable_const
        (Derivative.serreDerivative_mdifferentiable 4 (ModularFormClass.holo E₄))
    exact hs.add (ModularFormClass.holo E₆)
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [ramanujanFourFn_slash]
    exact ramanujanFourFn_zeroAtInfty

theorem ramanujanFourFn_eq_zero : ramanujanFourFn = 0 := by
  have hz : ramanujanFourCusp = 0 :=
    rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (by decide : (6 : ℤ) < 12)) _
  exact congrArg (fun f : CuspForm 𝒮ℒ 6 => (f : ℍ → ℂ)) hz

#print axioms ramanujanFourFn_eq_zero

end A000521Ramanujan

namespace A000521Ramanujan
open PowerSeries A000521EulerLogDerivative
open OMA.S_oeis_a000521 (E4 E6Z D)
open scoped Nat
local notation "θ" => A000521EulerLogDerivative.E

noncomputable def E2Z : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * (σ 1 n : ℤ)

private theorem E2Z_eq : E2Z = 1 - 24 * A := by
  ext n
  rw [E2Z, coeff_mk, map_sub, coeff_one,
    show (24 : PowerSeries ℤ) = C 24 by rw [map_ofNat], coeff_C_mul, A, coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn]

private noncomputable def tay (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private theorem tay_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (f * g) = tay f * tay g := by
  ext
  simp only [tay, PowerSeries.coeff_mk,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

private theorem tay_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (f - g) = tay f - tay g := by
  ext n
  rw [tay, coeff_mk, map_sub, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  simp [tay, mul_sub]

private theorem tay_smul (c : ℂ) (f : ℂ → ℂ) : tay (c • f) = c • tay f := by
  ext n
  simp [tay, smul_eq_mul, mul_left_comm]

private theorem tay_id : tay (id : ℂ → ℂ) = X := by
  ext n
  cases n with
  | zero => simp [tay]
  | succ n =>
    cases n with
    | zero => simp [tay]
    | succ n => simp [tay, iteratedDeriv_succ', PowerSeries.coeff_X]

private theorem tay_deriv (f : ℂ → ℂ) : tay (deriv f) = derivative ℂ (tay f) := by
  ext n
  simp only [coeff_derivative, tay, coeff_mk, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero]

private def c2 (m : ℕ) : ℂ := if m = 0 then 1 else -24 * (σ 1 m : ℂ)

private theorem E2_hasSum (τ : ℍ) :
    HasSum (fun m => c2 m • Periodic.qParam 1 τ ^ m) (E2 τ) := by
  simpa only [c2, Periodic.qParam, Complex.ofReal_one, div_one] using
    EisensteinSeries.hasSum_qExpansion_E2 (z := τ)

private theorem E2_coeff (n : ℕ) : coeff n (qExpansion 1 E2) = c2 n := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction (h := 1) (c := c2)
    one_pos E2_cusp_analytic E2_hasSum).hasFPowerSeriesAt
  have hp := E2_cusp_analytic.hasFPowerSeriesAt.eq_formalMultilinearSeries h1
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hp
  simpa only [FormalMultilinearSeries.coeff_ofScalars, qExpansion_coeff, div_eq_mul_inv, mul_comm]
    using hn

private theorem E2_map : qExpansion 1 E2 = PowerSeries.map (Int.castRingHom ℂ) E2Z := by
  ext n
  rw [E2_coeff, coeff_map, E2Z, coeff_mk]
  by_cases hn : n = 0 <;> simp [c2, hn]

private theorem E4_map : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4 := by
  ext n
  simpa using OMA.S_oeis_a000521.E4_analytic_coeff n

private theorem E6_map : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) E6Z := by
  ext n
  rw [E_qExpansion_coeff (k:=6) (by norm_num) ⟨3,rfl⟩]
  have hB : bernoulli 6 = 1 / 42 := by decide +kernel
  by_cases hn : n=0
  · simp [hn, E6Z]
  · simp only [hn, if_false, E6Z, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Int.coe_castRingHom]
    rw [hB]
    push_cast
    norm_num

private theorem map_E (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) (θ f) =
      θ (PowerSeries.map (Int.castRingHom ℂ) f) := by
  ext n
  rw [coeff_map, coeff_E, coeff_E, coeff_map, map_mul, map_natCast]

theorem ramanujanE4 : (3 : PowerSeries ℤ) * θ E4 = E2Z * E4 - E6Z := by
  let f4 := cuspFunction 1 E₄
  let f6 := cuspFunction 1 E₆
  let f2 := cuspFunction 1 E2
  let qD : ℂ → ℂ := id * deriv f4
  let g : ℂ → ℂ := (3 : ℂ) • qD
  let h : ℂ → ℂ := f2 * f4 - f6
  have ha4 : AnalyticAt ℂ f4 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have ha6 : AnalyticAt ℂ f6 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have ha2 : AnalyticAt ℂ f2 0 := E2_cusp_analytic
  have hag : AnalyticAt ℂ g 0 := (analyticAt_id.mul ha4.deriv).const_smul
  have hah : AnalyticAt ℂ h 0 := (ha2.mul ha4).sub ha6
  have hpt (z : ℍ) : g (Periodic.qParam 1 z) = h (Periodic.qParam 1 z) := by
    have hz := congrFun ramanujanFourFn_eq_zero z
    have hper4 := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
    simp only [ramanujanFourFn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Derivative.serreDerivative_apply, normalizedDeriv_eq_qParam_mul_deriv _ hper4
        (ModularFormClass.holo E₄) z] at hz
    simp only [g, h, qD, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, id_eq, f2, f4, f6]
    rw [UpperHalfPlane.eq_cuspFunction z one_ne_zero E2_periodic,
      SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₆ z one_mem_strictPeriods_SL one_ne_zero]
    norm_num at hz
    linear_combination hz
  have he : g =ᶠ[𝓝 0] h := by
    apply (hag.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hah.continuousAt).mp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
      self_mem_nhdsWithin] with q hq hq0
    have hn : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
    have hn0 : q ≠ 0 := hq0
    let z : ℍ := ⟨Periodic.invQParam 1 q,
      Periodic.im_invQParam_pos_of_norm_lt_one one_pos hn hn0⟩
    have hz : Periodic.qParam 1 z = q := Periodic.qParam_right_inv one_ne_zero hn0
    simpa only [hz] using hpt z
  have hh : tay g = tay h := by
    ext n
    simp only [tay, coeff_mk, he.iteratedDeriv_eq n]
  change tay ((3 : ℂ) • ((id : ℂ → ℂ) * deriv f4)) = tay (f2 * f4 - f6) at hh
  rw [tay_smul, tay_mul analyticAt_id ha4.deriv, tay_id, tay_deriv,
    tay_sub (ha2.mul ha4) ha6, tay_mul ha2 ha4] at hh
  change (3 : ℂ) • θ (qExpansion 1 E₄) =
    qExpansion 1 E2 * qExpansion 1 E₄ - qExpansion 1 E₆ at hh
  rw [E4_map, E2_map, E6_map, ← map_E] at hh
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
  simpa only [map_mul, map_sub, map_ofNat, Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat] using hh

private theorem theta_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    θ (f * g) = θ f * g + f * θ g := by
  simp only [A000521EulerLogDerivative.E, Derivation.leibniz, smul_eq_mul]
  ring

private theorem theta_pow {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    θ (f ^ n) = (n : PowerSeries R) * f ^ (n - 1) * θ f := by
  rw [A000521EulerLogDerivative.E, derivative_pow, A000521EulerLogDerivative.E]
  ring

private theorem theta_delta : θ (X * D) = E2Z * (X * D) := by
  have hD : θ D = -24 * A * D := by
    have hi : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
    simpa only [hi, PowerSeries.map_id, id_eq] using (E_map_denom (R := ℤ))
  have hX : θ (X : PowerSeries ℤ) = X := by simp [A000521EulerLogDerivative.E]
  rw [theta_mul, hD, hX, E2Z_eq]
  ring

theorem ramanujanE6 : (2 : PowerSeries ℤ) * θ E6Z = E2Z * E6Z - E4 ^ 2 := by
  have hd := OMA.S_oeis_a000521.E4_cube_sub_E6Z_sq
  have hdiff := congrArg (fun f : PowerSeries ℤ => θ f) hd
  have hsub (f g : PowerSeries ℤ) : θ (f-g) = θ f - θ g := by simp [A000521EulerLogDerivative.E, mul_sub]
  have hconst : θ (1728 : PowerSeries ℤ) = 0 := by
    unfold A000521EulerLogDerivative.E
    rw [show (1728 : PowerSeries ℤ) = C 1728 by rw [map_ofNat], derivative_C, mul_zero]
  rw [hsub, theta_pow, theta_pow, theta_mul, hconst, zero_mul, zero_add, theta_delta] at hdiff
  have h6 : E6Z ≠ 0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    simp [E6Z] at hh
  apply (mul_left_cancel₀ h6)
  push_cast at hdiff
  norm_num at hdiff
  linear_combination -(hdiff) + E4^2 * ramanujanE4 + E2Z * hd

#print axioms ramanujanE4
#print axioms ramanujanE6

end A000521Ramanujan

namespace A000521Ramanujan
open PowerSeries A000521EulerLogDerivative
open OMA.S_oeis_a000521 (E4 E6Z D qj)
local notation "θ" => A000521EulerLogDerivative.E

noncomputable abbrev jH : PowerSeries ℤ := qj - θ qj
noncomputable abbrev jR : PowerSeries ℤ := qj - 1728 * X
noncomputable abbrev jQ : PowerSeries ℤ := qj * jH * jR
noncomputable abbrev jN : PowerSeries ℤ :=
  7 * jQ - 6 * qj * jR * θ jH - (4 * jR + 3 * qj) * jH ^ 2

private theorem j_D_zero : constantCoeff D = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [D]

private theorem j_D_ne_zero : D ≠ 0 := by
  intro h
  have hh := j_D_zero
  rw [h, map_zero] at hh
  norm_num at hh

private theorem j_mul_D : qj * D = E4 ^ 3 := by
  rw [qj, mul_assoc, invOfUnit_mul _ _ (by simpa using j_D_zero), mul_one]

private theorem jR_mul_D : jR * D = E6Z ^ 2 := by
  unfold jR
  linear_combination j_mul_D + OMA.S_oeis_a000521.E4_cube_sub_E6Z_sq

private theorem j_theta_D : θ D = (E2Z - 1) * D := by
  have hi : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  have hD : θ D = -24 * A * D := by
    simpa only [hi, PowerSeries.map_id, id_eq] using (E_map_denom (R := ℤ))
  rw [hD, E2Z_eq]
  ring

private theorem jH_mul_D : jH * D = E4 ^ 2 * E6Z := by
  have h := congrArg (fun f : PowerSeries ℤ => θ f) j_mul_D
  rw [theta_mul, j_theta_D, theta_pow] at h
  push_cast at h
  unfold jH
  linear_combination -h - E4^2 * ramanujanE4 + E2Z * j_mul_D

theorem jH_sq : jH ^ 2 = E4 * qj * jR := by
  apply mul_left_cancel₀ (pow_ne_zero 2 j_D_ne_zero)
  linear_combination (jH*D + E4^2*E6Z) * jH_mul_D -
    E4^4 * jR_mul_D - E4*jR*D * j_mul_D

private theorem jH_deriv : 6 * θ jH = (E2Z + 6) * jH - (4 * jR + 3 * qj) * E4 := by
  have h := congrArg (fun f : PowerSeries ℤ => θ f) jH_mul_D
  rw [theta_mul, j_theta_D, theta_mul, theta_pow] at h
  push_cast at h
  norm_num at h
  apply mul_left_cancel₀ j_D_ne_zero
  linear_combination 6*h + 4*E4*E6Z*ramanujanE4 + 3*E4^2*ramanujanE6 -
    7*E2Z*jH_mul_D + 4*E4*jR_mul_D + 3*E4*j_mul_D

theorem jQ_constantCoeff : constantCoeff jQ = 1 := by
  have hj : constantCoeff qj = 1 := by
    have hh := congrArg (constantCoeff (R := ℤ)) j_mul_D
    simpa [j_D_zero, ← coeff_zero_eq_constantCoeff_apply E4, E4] using hh
  have hθ : constantCoeff (θ qj) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_E]
    simp
  simp [jQ, jH, jR, hj, hθ]

theorem j_logderiv_polynomial_identity : (24 : PowerSeries ℤ) * jQ * A = jN := by
  have hd := jH_deriv
  rw [E2Z_eq] at hd
  unfold jN jQ
  linear_combination qj*jR*hd + (4*jR + 3*qj)*jH_sq

#print axioms jH_sq
#print axioms jQ_constantCoeff
#print axioms j_logderiv_polynomial_identity
end A000521Ramanujan
