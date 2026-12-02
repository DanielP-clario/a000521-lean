import Mathlib
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
section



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



open scoped BigOperators
namespace JKloosterman

abbrev unitProj (m g : ℕ) : (ZMod (m*g))ˣ →* (ZMod m)ˣ :=
  ZMod.unitsMap (dvd_mul_right m g)

private theorem unitProj_val {m g : ℕ} (u : (ZMod (m*g))ˣ) :
    (unitProj m g u).val = leftProj m g u.val := rfl

theorem unitProj_fiber_card (m g : ℕ) [NeZero m] [NeZero g] (v : (ZMod m)ˣ) :
    Fintype.card {u : (ZMod (m*g))ˣ // unitProj m g u = v} ≤ g := by
  classical
  let f (u : {u : (ZMod (m*g))ˣ // unitProj m g u = v}) : ZMod g :=
    highDigit u.val.val
  have hf : Function.Injective f := by
    intro u v' he
    apply Subtype.ext
    apply Units.ext
    apply (digitEquiv m g).symm.injective
    apply Prod.ext
    · change lowDigit u.val.val = lowDigit v'.val.val
      rw [low_eq_cast, low_eq_cast, ← unitProj_val, ← unitProj_val, u.property, v'.property]
    · exact he
  simpa only [ZMod.card] using Fintype.card_le_of_injective f hf

theorem unitProj_kernel_card (m g : ℕ) [NeZero m] [NeZero g] :
    Fintype.card (unitProj m g).ker ≤ g := by
  classical
  let e : (unitProj m g).ker ≃ {u : (ZMod (m*g))ˣ // unitProj m g u = 1} :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  rw [Fintype.card_congr e]
  exact unitProj_fiber_card m g 1

private noncomputable def unitProjFiberEquiv (m g : ℕ) [NeZero m] [NeZero g] (v : (ZMod m)ˣ) :
    {u : (ZMod (m*g))ˣ // unitProj m g u = v} ≃ (unitProj m g).ker :=
  MonoidHom.fiberEquivKerOfSurjective (ZMod.unitsMap_surjective (dvd_mul_right m g)) v

theorem unitProj_sum (m g : ℕ) [NeZero m] [NeZero g] (F : (ZMod m)ˣ → ℂ) :
    (∑ u : (ZMod (m*g))ˣ, F (unitProj m g u)) =
      (Fintype.card (unitProj m g).ker : ℂ) * ∑ v : (ZMod m)ˣ, F v := by
  classical
  let p := unitProj m g
  calc
    _ = ∑ w : (Σ v : (ZMod m)ˣ, {u : (ZMod (m*g))ˣ // p u=v}), F (p w.2.val) :=
      ((Equiv.sigmaFiberEquiv p).sum_comp (fun u => F (p u))).symm
    _ = ∑ v : (ZMod m)ˣ, ∑ _u : {u : (ZMod (m*g))ˣ // p u=v}, F v := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      rw [u.property]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hc : Fintype.card {u : (ZMod (m*g))ˣ // p u=v} =
          Fintype.card (unitProj m g).ker := Fintype.card_congr (unitProjFiberEquiv m g v)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

theorem kloosterman_scale_common (m g : ℕ) [NeZero m] [NeZero g] (a b : ℕ) :
    kloosterman ((g*a:ℕ) : ZMod (m*g)) ((g*b:ℕ) : ZMod (m*g)) =
      (Fintype.card (unitProj m g).ker : ℂ) * kloosterman (a:ZMod m) (b:ZMod m) := by
  classical
  unfold kloosterman
  rw [← unitProj_sum]
  apply Finset.sum_congr rfl
  intro u _
  push_cast
  rw [show (g:ZMod (m*g))*a*u.val + (g:ZMod (m*g))*b*(u⁻¹).val =
      (g:ZMod (m*g))*((a:ZMod (m*g))*u.val + (b:ZMod (m*g))*(u⁻¹).val) by ring,
    conductor_left]
  simp only [map_add, map_mul, map_natCast, ← unitProj_val, map_inv]

theorem kloosterman_scale_common_norm_le (m g : ℕ) [NeZero m] [NeZero g] (a b : ℕ) :
    ‖kloosterman ((g*a:ℕ) : ZMod (m*g)) ((g*b:ℕ) : ZMod (m*g))‖ ≤
      (g:ℝ) * ‖kloosterman (a:ZMod m) (b:ZMod m)‖ := by
  rw [kloosterman_scale_common, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast unitProj_kernel_card m g) (norm_nonneg _)

theorem kloosterman_symm {k : ℕ} [NeZero k] (a b : ZMod k) :
    kloosterman a b = kloosterman b a := by
  unfold kloosterman
  calc
    _ = ∑ x : (ZMod k)ˣ, ZMod.stdAddChar (b*(x⁻¹ : (ZMod k)ˣ).val+a*x.val) := by
      simp only [add_comm]
    _ = _ := by
      simpa only [Equiv.inv_apply, inv_inv] using
        Equiv.sum_comp (Equiv.inv (ZMod k)ˣ)
          (fun x : (ZMod k)ˣ => ZMod.stdAddChar (b*x.val+a*(x⁻¹).val))

#print axioms unitProj_fiber_card
#print axioms unitProj_kernel_card
#print axioms kloosterman_scale_common
#print axioms kloosterman_scale_common_norm_le
#print axioms kloosterman_symm
end JKloosterman

namespace JKloosterman

theorem unitProj_kernel_totient (m g : ℕ) [NeZero m] [NeZero g] :
    (Fintype.card (unitProj m g).ker : ℂ) =
      (Nat.totient (m*g):ℂ)/(Nat.totient m:ℂ) := by
  have H := unitProj_sum m g (fun _ => (1:ℂ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient] at H
  exact (eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne')).2 H.symm

theorem kloosterman_scale_common_totient (m g : ℕ) [NeZero m] [NeZero g] (a b : ℕ) :
    kloosterman ((g*a:ℕ) : ZMod (m*g)) ((g*b:ℕ) : ZMod (m*g)) =
    ((Nat.totient (m*g):ℂ)/(Nat.totient m:ℂ)) * kloosterman (a:ZMod m) (b:ZMod m) := by
  rw [kloosterman_scale_common, unitProj_kernel_totient]

#print axioms kloosterman_scale_common_totient
end JKloosterman


namespace JKloosterman

private def PrimitivePair {k : ℕ} (a b : ZMod k) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ hp : p ∣ k,
    ZMod.castHom hp (ZMod p) a ≠ 0 ∨ ZMod.castHom hp (ZMod p) b ≠ 0

private theorem PrimitivePair.twist {k l : ℕ} (hl : l ∣ k) {a b : ZMod k}
    (h : PrimitivePair a b) (t : (ZMod l)ˣ) :
    PrimitivePair (ZMod.castHom hl (ZMod l) a * t.val)
      (ZMod.castHom hl (ZMod l) b * t.val) := by
  intro p hp hpl
  let f := ZMod.castHom hpl (ZMod p)
  have hc (z : ZMod k) : f (ZMod.castHom hl (ZMod l) z) =
      ZMod.castHom (hpl.trans hl) (ZMod p) z :=
    DFunLike.congr_fun (ZMod.castHom_comp hpl hl) z
  let : Fact p.Prime := ⟨hp⟩
  have ht : f t.val ≠ 0 := (t.isUnit.map f).ne_zero
  rcases h p hp (hpl.trans hl) with ha | hb
  · left
    change f (_ * _) ≠ 0
    rw [map_mul, hc]
    exact mul_ne_zero ha ht
  · right
    change f (_ * _) ≠ 0
    rw [map_mul, hc]
    exact mul_ne_zero hb ht

private theorem primitive_bound_parity (k : ℕ) [NeZero k] (a b : ZMod k)
    (hab : PrimitivePair a b) : ‖kloosterman a b‖ ≤ target k := by
  let P (k : ℕ) := ∀ [NeZero k] (a b : ZMod k), PrimitivePair a b → ‖kloosterman a b‖ ≤ target k
  have hp0 : P 0 := by
    intro inst _ _ _
    exact (NeZero.ne 0 rfl).elim
  have hpP (p m : ℕ) (hp : p.Prime) : P (p^m) := by
    cases m with
    | zero =>
      have hone : P 1 := by
        intro inst a b _
        rw [kloosterman_one]
        norm_num [target, parityFactor]
      rw [pow_zero]
      exact @hone
    | succ m =>
      intro inst a b hab
      let : NeZero p := ⟨hp.ne_zero⟩
      have hf : parityFactor (p^(m+1)) = if p=2 then (2:ℝ) else 1 := by
        simp only [parityFactor, Nat.odd_pow_iff (by omega : m+1 ≠ 0)]
        rcases hp.eq_two_or_odd with h|h
        · simp [h]
        · have hs : p ≠ 2 := by rintro rfl; norm_num at h
          have ho : Odd p := Nat.odd_iff.mpr h
          simp [ho, hs]
      have hd : p ∣ p^(m+1) := dvd_pow_self p (by omega)
      have hu (z : ZMod (p^(m+1))) (hz : ZMod.castHom hd (ZMod p) z ≠ 0) : IsUnit z := by
        rw [← ZMod.natCast_zmod_val z] at hz ⊢
        rw [map_natCast] at hz
        have hz' : ¬ p ∣ z.val := fun H => hz ((ZMod.natCast_eq_zero_iff z.val p).2 H)
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).2 hz'
      have H (a b : ZMod (p^(m+1))) (ha : IsUnit a) :
          ‖kloosterman a b‖ ≤ target (p^(m+1)) := by
        simpa only [target, hf, IsUnit.unit_spec] using
          prime_pow_divisor_bound hp (by omega : 1 ≤ m+1) ha.unit b
      rcases hab p hp hd with ha | hb
      · exact H a b (hu a ha)
      · rw [kloosterman_symm a b]
        exact H b a (hu b hb)
  have hpC (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (h : m.Coprime n)
      (ihm : P m) (ihn : P n) : P (m*n) := by
    intro inst a b hab
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    rw [kloosterman_crt h, norm_mul]
    exact (mul_le_mul (ihm _ _ (hab.twist (dvd_mul_right m n) (twistL h)))
      (ihn _ _ (hab.twist (dvd_mul_left n m) (twistR h))) (norm_nonneg _) (target_nonneg m)).trans
        (target_mul h).ge
  have H : P k := Nat.recOnPrimeCoprime (motive := P) hp0 hpP hpC k
  exact H a b hab

private theorem primitive_bound {k : ℕ} [NeZero k] {a b : ZMod k} (h : PrimitivePair a b) :
    ‖kloosterman a b‖ ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
  refine (primitive_bound_parity k a b h).trans ?_
  unfold target parityFactor
  split_ifs
  · gcongr; norm_num
  · rfl

#print axioms primitive_bound
end JKloosterman


namespace JKloosterman

theorem kloosterman_nat_bound (k m n : ℕ) [NeZero k] (hn : 0 < n) :
    ‖kloosterman (m : ZMod k) (n : ZMod k)‖ ≤
      2 * (n:ℝ) * (k.divisors.card:ℝ) * (k:ℝ)^(3/4:ℝ) := by
  let g := (m.gcd n).gcd k
  have gd : g ∣ m.gcd n := Nat.gcd_dvd_left _ _
  have gk : g ∣ k := Nat.gcd_dvd_right _ _
  have gm : g ∣ m := gd.trans (Nat.gcd_dvd_left _ _)
  have gn : g ∣ n := gd.trans (Nat.gcd_dvd_right _ _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos k)
  let m₁ := m/g
  let n₁ := n/g
  let k₁ := k/g
  have hm₁ : g*m₁ = m := Nat.mul_div_cancel' gm
  have hn₁ : g*n₁ = n := Nat.mul_div_cancel' gn
  have hk₁ : g*k₁ = k := Nat.mul_div_cancel' gk
  have hprod : k₁*g = k := by rwa [mul_comm]
  let : NeZero g := ⟨hg.ne'⟩
  let : NeZero k₁ := ⟨fun h => by rw [h, mul_zero] at hk₁; exact NeZero.ne k hk₁.symm⟩
  have hpr : PrimitivePair (m₁ : ZMod k₁) (n₁ : ZMod k₁) := by
    intro p hp hpk
    by_contra! h
    simp only [map_natCast, ZMod.natCast_eq_zero_iff] at h
    have H := Nat.dvd_gcd (Nat.dvd_gcd (Nat.mul_dvd_mul_left g h.1)
      (Nat.mul_dvd_mul_left g h.2)) (Nat.mul_dvd_mul_left g hpk)
    rw [hm₁, hn₁, hk₁] at H
    change g*p ∣ g at H
    have hle := Nat.le_of_dvd hg H
    have : g*1 < g*p := Nat.mul_lt_mul_of_pos_left hp.one_lt hg
    omega
  have H (K : ℕ) [NeZero K] (hK : k₁*g = K) :
      ‖kloosterman ((g*m₁:ℕ) : ZMod K) ((g*n₁:ℕ) : ZMod K)‖ ≤
        (g:ℝ) * ‖kloosterman (m₁:ZMod k₁) (n₁:ZMod k₁)‖ := by
    subst K
    exact kloosterman_scale_common_norm_le k₁ g m₁ n₁
  have HS := H k hprod
  rw [hm₁, hn₁] at HS
  have hkdiv : k₁ ∣ k := ⟨g, hprod.symm⟩
  have hdc : k₁.divisors.card ≤ k.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne k) hkdiv)
  calc
    _ ≤ (g:ℝ) * ‖kloosterman (m₁:ZMod k₁) (n₁:ZMod k₁)‖ := HS
    _ ≤ (g:ℝ) * (2 * (k₁.divisors.card:ℝ) * (k₁:ℝ)^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (primitive_bound hpr) (by positivity)
    _ ≤ (n:ℝ) * (2 * (k.divisors.card:ℝ) * (k:ℝ)^(3/4:ℝ)) := by
      have hg' : (g:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn gn
      have hd' : (k₁.divisors.card:ℝ) ≤ k.divisors.card := by exact_mod_cast hdc
      have hk' : (k₁:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (NeZero.pos k) hkdiv
      gcongr
    _ = _ := by ring

#print axioms kloosterman_nat_bound
end JKloosterman




set_option maxHeartbeats 1500000

open Finset MeasureTheory Set

namespace JDivisorCore

noncomputable def w (n : ℕ) : ℝ := (n:ℝ) ^ (-9/8:ℝ)
noncomputable def v (n : ℕ) : ℝ := (n.divisors.card : ℝ) * w n

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity
private theorem v_nonneg (n : ℕ) : 0 ≤ v n := mul_nonneg (Nat.cast_nonneg _) (w_nonneg _)


open scoped Interval
theorem w_partial (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range N, w (i+1)) ≤ 9 := by
  let f (x : ℝ) := x^(-9/8:ℝ)
  let a := N-1
  have hn : N = a+1 := by dsimp [a]; omega
  have H := AntitoneOn.sum_le_integral (x₀:=(1:ℝ)) (a:=a)
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-9/8:ℝ) ≤ 0)).mono
      (show Set.Icc (1:ℝ) (1+(a:ℝ)) ⊆ Set.Ioi 0 from fun _ hx =>
        zero_lt_one.trans_le hx.1))
  have he : (1:ℝ)+(a:ℝ) = N := by exact_mod_cast (show 1+a=N by omega)
  rw [he] at H
  have hsum : (∑ i ∈ Finset.range N, w (i+1)) =
    1 + ∑ i ∈ Finset.range a, f (1+((i+1:ℕ):ℝ)) := by
    conv_lhs => rw [hn, Finset.sum_range_succ']
    simp only [w, Nat.cast_one, Nat.zero_add, Real.one_rpow]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [f]
    push_cast
    ring_nf
  rw [hsum]
  refine (add_le_add_right H 1).trans ?_
  rw [integral_rpow (Or.inr ⟨by norm_num, by
    have HN : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [Set.uIcc_of_le HN]
    norm_num⟩)]
  norm_num
  have hp : 0 ≤ (N:ℝ)^(-1/8:ℝ) := by positivity
  linarith

theorem w_sum : Summable w ∧ (∑' n, w n) ≤ 9 := by
  have hp (N : ℕ) : (∑ i ∈ Finset.range N, w i) ≤ 9 := by
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      have hz : w 0 = 0 := by norm_num [w, Real.zero_rpow]
      rw [hz, add_zero]
      cases N with
      | zero => simp
      | succ N => exact w_partial _ (by omega)
  exact ⟨summable_of_sum_range_le w_nonneg hp, Real.tsum_le_of_sum_range_le w_nonneg hp⟩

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

theorem tau_partial (N : ℕ) : (∑ n ∈ Finset.range N, v n) ≤ 81 := by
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
  have hw : (∑ i ∈ R, w i) ≤ 9 :=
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


theorem upper (N : ℕ) :
    (∑ i ∈ Finset.range N, v (i+1)) ≤ 81 := by
  have H := tau_partial (N+1)
  rw [Finset.sum_range_succ'] at H
  simpa only [show v 0 = 0 by norm_num [v, w, Real.zero_rpow], add_zero] using H

#print axioms upper
end JDivisorCore







open scoped MatrixGroups
open UpperHalfPlane ModularForm EisensteinSeries Matrix

namespace OMA.S_oeis_a000521

noncomputable def jUpper (τ : UpperHalfPlane) : ℂ :=
  (E₄ τ)^3 / ModularForm.discriminant τ

theorem jUpper_smul (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    jUpper (γ • τ) = jUpper τ := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have gh : G ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have he := SlashInvariantForm.slash_action_eqn'' E₄ gh τ
  have hd := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant gh τ
  change E₄ (γ • τ) = (denom G τ)^ (4:ℤ) * E₄ τ at he
  change ModularForm.discriminant (γ • τ) =
    (denom G τ)^(12:ℤ) * ModularForm.discriminant τ at hd
  simp only [zpow_ofNat] at he hd
  rw [jUpper, jUpper, he, hd]
  rw [mul_pow, ← pow_mul]
  have hz : (denom G τ)^(12:ℕ) ≠ 0 := pow_ne_zero _ (denom_ne_zero G τ)
  exact mul_div_mul_left _ _ hz

def fareyMatrix (h k h' m : ℤ) (hb : h' * h + 1 = k * m) : SL(2, ℤ) :=
  ⟨!![h', -m; k, -h], by
    rw [Matrix.det_fin_two_of]
    linarith⟩

theorem farey_bezout (h k : ℕ) (hc : h.Coprime k) :
    ∃ h' m : ℤ, h' * (h:ℤ) + 1 = (k:ℤ) * m := by
  refine ⟨-h.gcdA k, h.gcdB k, ?_⟩
  have H := Nat.gcd_eq_gcd_ab h k
  rw [hc.gcd_eq_one, Nat.cast_one] at H
  linarith

theorem fareyMatrix_smul (h k h' m : ℤ) (hb : h' * h + 1 = k * m)
    (hk : k ≠ 0) (τ : UpperHalfPlane) :
    ((fareyMatrix h k h' m hb • τ : UpperHalfPlane) : ℂ) =
    (h':ℂ)/(k:ℂ) - 1/((k:ℂ)^2*((τ:ℂ)-(h:ℂ)/(k:ℂ))) := by
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hbC : (h':ℂ)*(h:ℂ)+1=(k:ℂ)*(m:ℂ) := by exact_mod_cast hb
  have hd : (k:ℂ)*(τ:ℂ)-(h:ℂ) ≠ 0 := by
    intro hz
    have hz' := congrArg Complex.im hz
    simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, sub_zero, Complex.zero_im] at hz'
    exact (mul_ne_zero (by exact_mod_cast hk) τ.im_ne_zero) hz'
  have hs : (k:ℂ)^2*((τ:ℂ)-(h:ℂ)/(k:ℂ)) =
      (k:ℂ)*((k:ℂ)*(τ:ℂ)-(h:ℂ)) := by
    field_simp
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [fareyMatrix, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_int_eq, Int.coe_castRingHom,
    Complex.ofReal_intCast, Int.cast_neg, Complex.ofReal_neg, ← sub_eq_add_neg]
  change ((h':ℂ)*(τ:ℂ)-(m:ℂ))/((k:ℂ)*(τ:ℂ)-(h:ℂ)) = _
  rw [hs]
  let d : ℂ := (k:ℂ)*(τ:ℂ)-(h:ℂ)
  change ((h':ℂ)*(τ:ℂ)-(m:ℂ))/d = (h':ℂ)/(k:ℂ) - 1/((k:ℂ)*d)
  have he : (h':ℂ)*(τ:ℂ)-(m:ℂ) = ((h':ℂ)/(k:ℂ))*d - 1/(k:ℂ) := by
    dsimp [d]
    field_simp
    linear_combination hbC
  rw [he, sub_div, mul_div_cancel_right₀ _ hd, div_div]

theorem jUpper_farey (h k h' m : ℤ) (hb : h' * h + 1 = k * m) (τ : UpperHalfPlane) :
    jUpper (fareyMatrix h k h' m hb • τ) = jUpper τ := jUpper_smul _ _

#print axioms jUpper_smul
#print axioms farey_bezout
#print axioms fareyMatrix_smul
#print axioms jUpper_farey

end OMA.S_oeis_a000521


open scoped BigOperators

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
open scoped BigOperators

noncomputable def DPartial (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24

private theorem DPartial_succ_coeff (n N : ℕ) (hn : n ≤ N) :
    coeff n (DPartial (N+1)) = coeff n (DPartial N) := by
  let T : PowerSeries ℤ := X^(N+1)
  have hd : (1-T) - 1 ∣ (1-T)^24 - 1 := sub_one_dvd_pow_sub_one _ _
  obtain ⟨R,hR⟩ := hd
  have he : (1-T)^24 - 1 = T * (-R) := by rw [hR]; ring
  have hstep : DPartial (N+1) = DPartial N * (1-T)^24 := by
    exact Finset.prod_range_succ _ _
  have hdiff : DPartial (N+1) - DPartial N = (DPartial N * (-R)) * X^(N+1) := by
    calc
      _ = DPartial N * ((1-T)^24-1) := by rw [hstep, mul_sub, mul_one]
      _ = _ := by
        rw [he]
        change DPartial N * (T * (-R)) = (DPartial N * (-R)) * T
        ring
  apply sub_eq_zero.mp
  rw [← map_sub, hdiff, coeff_mul_X_pow', if_neg (by omega : ¬ N+1 ≤ n)]

theorem DPartial_coeff (n N : ℕ) (hn : n ≤ N) :
    coeff n (DPartial N) = coeff n D := by
  induction N, hn using Nat.le_induction with
  | base => simp [D, DPartial]
  | succ N hn ih => exact (DPartial_succ_coeff n N hn).trans ih

#print axioms DPartial_coeff
end OMA.S_oeis_a000521

open scoped BigOperators
namespace OMA.S_oeis_a000521

private def CoeffMajorizes (p q : Polynomial ℤ) : Prop :=
  ∀ n, |p.coeff n| ≤ q.coeff n

private theorem major_one : CoeffMajorizes 1 1 := by
  intro n
  by_cases hn : n=0 <;> simp [Polynomial.coeff_one, hn]

private theorem major_mul {a b c d : Polynomial ℤ}
    (h₁ : CoeffMajorizes a b) (h₂ : CoeffMajorizes c d) :
    CoeffMajorizes (a*c) (b*d) := by
  intro n
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [abs_mul]
  exact mul_le_mul (h₁ p.1) (h₂ p.2) (abs_nonneg _) ((abs_nonneg _).trans (h₁ p.1))

private theorem major_pow {a b : Polynomial ℤ} (h : CoeffMajorizes a b) (k : ℕ) :
    CoeffMajorizes (a^k) (b^k) := by
  induction k with
  | zero => simpa only [pow_zero] using major_one
  | succ k ih => simpa only [pow_succ] using major_mul ih h

private theorem major_factor {m : ℕ} (hm : 0 < m) :
    CoeffMajorizes (1 - (Polynomial.X : Polynomial ℤ)^m) (1 + Polynomial.X^m) := by
  intro n
  by_cases h0 : n=0 <;> by_cases he : n=m
  · omega
  · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, h0, (Nat.ne_of_gt hm).symm]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, he, Nat.ne_of_gt hm]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, h0, he]

private noncomputable def Ppol (N : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range N, (1 - Polynomial.X^(k+1))^24

private noncomputable def Qpol (N : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range N, (1 + Polynomial.X^(k+1))^24

private theorem Ppol_coe (N : ℕ) : (Ppol N : PowerSeries ℤ) = DPartial N := by
  induction N with
  | zero => simp [Ppol, DPartial]
  | succ N ih =>
    rw [Ppol, DPartial, Finset.prod_range_succ, Finset.prod_range_succ,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact congrArg (· * _) ih

private theorem Qpol_dominates (N : ℕ) : CoeffMajorizes (Ppol N) (Qpol N) := by
  induction N with
  | zero => simpa [Ppol, Qpol] using major_one
  | succ N ih =>
    simp only [Ppol, Qpol, Finset.prod_range_succ]
    exact major_mul ih (major_pow (major_factor (Nat.succ_pos _)) 24)

private theorem coeff_le_eval (p : Polynomial ℤ) (hp : ∀ i, 0 ≤ p.coeff i)
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (p.coeff n : ℝ)*r^n ≤ p.eval₂ (Int.castRingHom ℝ) r := by
  classical
  rw [Polynomial.eval₂_eq_sum]
  change (p.coeff n : ℝ)*r^n ≤ ∑ j ∈ p.support, (p.coeff j : ℝ)*r^j
  by_cases hn : n ∈ p.support
  · exact Finset.single_le_sum (f:=fun j => (p.coeff j : ℝ)*r^j)
      (fun j _ => mul_nonneg (by exact_mod_cast hp j) (pow_nonneg hr _)) hn
  · have hz := Polynomial.notMem_support_iff.mp hn
    simp only [hz, Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hp j) (pow_nonneg hr _))

private theorem Qpol_eval (N : ℕ) (r : ℝ) :
    (Qpol N).eval₂ (Int.castRingHom ℝ) r = ∏ k ∈ Finset.range N, (1+r^(k+1))^24 := by
  change Polynomial.eval₂RingHom (Int.castRingHom ℝ) r (Qpol N) = _
  rw [Qpol, map_prod]
  simp [Polynomial.eval₂_pow]

private theorem prod_exp_bound (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    (∏ k ∈ Finset.range N, (1+r^(k+1))^24) ≤ Real.exp (24*r/(1-r)) := by
  have l₁ : (∏ k ∈ Finset.range N, (1+r^(k+1))^24) ≤
      ∏ k ∈ Finset.range N, (Real.exp (r^(k+1)))^24 := by
    refine Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => ?_)
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (r^(k+1))) _
  refine l₁.trans ?_
  simp_rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hs : (∑ k ∈ Finset.range N, r^(k+1)) ≤ r/(1-r) := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [div_eq_mul_inv, mul_comm r]
    apply mul_le_mul_of_nonneg_right _ hr
    rw [← tsum_geometric_of_lt_one hr h1]
    exact (summable_geometric_of_lt_one hr h1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem Ppol_weighted_bound (N n : ℕ) (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    (|(Ppol N).coeff n| : ℝ)*r^n ≤ Real.exp (24*r/(1-r)) := by
  have hdom := Qpol_dominates N
  have hN (i : ℕ) : 0 ≤ (Qpol N).coeff i := (abs_nonneg _).trans (hdom i)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hdom n) (pow_nonneg hr n)).trans
    ((coeff_le_eval (Qpol N) hN r hr n).trans (by rw [Qpol_eval]; exact prod_exp_bound N r hr h1))

end OMA.S_oeis_a000521

open Filter Topology
open scoped BigOperators
namespace OMA.S_oeis_a000521

private theorem Ppol_coeff_eq (n N : ℕ) (hn : n ≤ N) :
    (Ppol N).coeff n = PowerSeries.coeff n D := by
  rw [← Polynomial.coeff_coe, Ppol_coe]
  exact DPartial_coeff n N hn

private theorem Ppol_eval (N : ℕ) (q : ℂ) :
    (∑' n : ℕ, ((Ppol N).coeff n : ℂ)*q^n) =
      ∏ k ∈ Finset.range N, (1-q^(k+1))^24 := by
  have he : (∑' n : ℕ, ((Ppol N).coeff n : ℂ)*q^n) =
      (Ppol N).eval₂ (Int.castRingHom ℂ) q := by
    rw [Polynomial.eval₂_eq_sum]
    change _ = ∑ n ∈ (Ppol N).support, ((Ppol N).coeff n : ℂ)*q^n
    apply tsum_eq_sum
    intro n hn
    simp [Polynomial.notMem_support_iff.mp hn]
  rw [he]
  change Polynomial.eval₂RingHom (Int.castRingHom ℂ) q (Ppol N) = _
  rw [Ppol, map_prod]
  simp [Polynomial.eval₂_pow]

/-- On the open unit disc, the formal discriminant denominator sums
absolutely to its analytic Euler product. -/
theorem D_bridge (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n‖) ∧
    HasSum (fun n : ℕ => ((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n)
      (∏' k : ℕ, (1-q^(k+1))^24) := by
  let r : ℝ := (1+‖q‖)/2
  have hra : ‖q‖ < r := by dsimp [r]; linarith
  have hr : 0 < r := (norm_nonneg q).trans_lt hra
  have hr1 : r < 1 := by dsimp [r]; linarith
  let C := Real.exp (24*r/(1-r))
  let bound (n : ℕ) := C*(‖q‖/r)^n
  have hsum : Summable bound :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) hr.le)
      ((div_lt_one hr).2 hra)).mul_left _
  have hbound (N n : ℕ) : ‖((Ppol N).coeff n : ℂ)*q^n‖ ≤ bound n := by
    rw [norm_mul, norm_pow]
    have hC : |((Ppol N).coeff n : ℝ)| *r^n ≤ C := by
      simpa only [Int.cast_abs] using Ppol_weighted_bound N n r hr.le hr1
    have hc : ‖((Ppol N).coeff n : ℂ)‖ = |((Ppol N).coeff n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hc]
    have hh := mul_le_mul_of_nonneg_right hC (pow_nonneg (div_nonneg (norm_nonneg q) hr.le) n)
    have hh' : r^n * (‖q‖/r)^n = ‖q‖^n := by
      rw [← mul_pow, show r*(‖q‖/r)=‖q‖ by field_simp]
    rwa [mul_assoc, hh'] at hh
  have hf (n : ℕ) : Tendsto (fun N => ((Ppol N).coeff n : ℂ)*q^n) atTop
      (𝓝 (((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N hn
    rw [Ppol_coeff_eq n N hn]
  have hseries : Tendsto (fun N => ∑' n : ℕ, ((Ppol N).coeff n : ℂ)*q^n) atTop
      (𝓝 (∑' n : ℕ, ((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n)) :=
    tendsto_tsum_of_dominated_convergence hsum hf (Eventually.of_forall hbound)
  have hprod := ((ModularForm.multipliable_one_sub_pow hq).pow 24).hasProd.tendsto_prod_nat
  simp_rw [Ppol_eval] at hseries
  have he := tendsto_nhds_unique hseries hprod
  have hnorm : Summable (fun n : ℕ => ‖((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n‖) := by
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    simpa only [Ppol_coeff_eq n n le_rfl] using hbound n n
  refine ⟨hnorm, ?_⟩
  rw [← he]
  exact hnorm.of_norm.hasSum

theorem D_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n)
      (∏' k : ℕ, (1-q^(k+1))^24) := (D_bridge q hq).2

theorem D_to_discriminant (q : ℂ) (hq : ‖q‖ < 1) :
    q * (∑' n : ℕ, ((PowerSeries.coeff (R:=ℤ) n D : ℤ) : ℂ)*q^n) =
      UpperHalfPlane.cuspFunction 1 ModularForm.discriminant q := by
  rw [(D_hasSum q hq).tsum_eq]
  exact (ModularForm.discriminant_cuspFunction_eqOn
    (by simpa only [Metric.mem_ball, dist_zero_right] using hq)).symm

#print axioms D_bridge
#print axioms D_to_discriminant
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

open ModularForm EisensteinSeries ArithmeticFunction UpperHalfPlane
open scoped BigOperators
namespace OMA.S_oeis_a000521

noncomputable def Dan (q : ℂ) : ℂ := ∏' k : ℕ, (1-q^(k+1))^24

noncomputable def Ean : ℂ → ℂ := cuspFunction 1 E₄

noncomputable def qan (q : ℂ) : ℂ := Ean q ^ 3 / Dan q

private noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private theorem taylorPS_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (f*g) = taylorPS f * taylorPS g := by
  ext
  simp only [taylorPS, PowerSeries.coeff_mk,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

private theorem Ean_diff : DifferentiableOn ℂ Ean (Metric.ball 0 1) := by
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
    (by simpa only [Metric.mem_ball, dist_zero_right] using hq)).differentiableWithinAt

private theorem Dan_diff : DifferentiableOn ℂ Dan (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow 24

private theorem Dan_nonzero (q : ℂ) (hq : ‖q‖ < 1) : Dan q ≠ 0 := by
  have hs : Summable (fun k : ℕ => ‖-q^(k+1)‖) := by
    simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖
  have h (k : ℕ) : 1 + -(q^(k+1)) ≠ 0 := by
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro he
    have hh := congrArg norm he
    simp only [norm_one, norm_pow] at hh
    have hl := pow_lt_one₀ (norm_nonneg q) hq (by omega : k+1 ≠ 0)
    linarith
  have h0 := tprod_one_add_ne_zero_of_summable h hs
  unfold Dan
  rw [(ModularForm.multipliable_one_sub_pow hq).tprod_pow]
  exact pow_ne_zero _ (by simpa [sub_eq_add_neg] using h0)

private theorem qan_diff : DifferentiableOn ℂ qan (Metric.ball 0 1) :=
  (Ean_diff.pow 3).div Dan_diff
    (fun q hq => Dan_nonzero q (by simpa only [Metric.mem_ball, dist_zero_right] using hq))

private theorem Dan_taylor : taylorPS Dan = PowerSeries.map (Int.castRingHom ℂ) D := by
  let c (n : ℕ) : ℂ := (PowerSeries.coeff (R:=ℤ) n D : ℤ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r : NNReal := 1/2
  have hr : 0 < r := by norm_num [r]
  have hp : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have h := (D_bridge ((r:ℝ):ℂ) (by norm_num [r])).1
    change Summable (fun n => ‖c n * (((r:ℝ):ℂ)^n)‖) at h
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_of_nonneg r.coe_nonneg]
      using h
  have hball : HasFPowerSeriesOnBall Dan p 0 (r : ENNReal) := by
    refine ⟨hp, by exact_mod_cast hr, ?_⟩
    intro q hq
    have hx : ‖q‖ < 1 := by
      have hh : ‖q‖ < (r:ℝ) := by
        simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hq
      exact hh.trans (by norm_num [r])
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, Dan]
      using D_hasSum q hx
  have h := hball.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hball.analyticAt.hasFPowerSeriesAt
  ext n
  have hn := congrArg (fun Q : FormalMultilinearSeries ℂ ℂ ℂ => Q.coeff n) h
  simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hn
  simpa only [div_eq_mul_inv, mul_comm, taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_map, Int.coe_castRingHom, c]
    using hn.symm

private theorem Ean_taylor : taylorPS Ean = PowerSeries.map (Int.castRingHom ℂ) E4 := by
  ext n
  simpa only [Ean, taylorPS, PowerSeries.coeff_mk, qExpansion_coeff, PowerSeries.coeff_map, Int.coe_castRingHom]
    using E4_analytic_coeff n

end OMA.S_oeis_a000521

open Filter Topology
open ModularForm EisensteinSeries ArithmeticFunction UpperHalfPlane
namespace OMA.S_oeis_a000521

private theorem taylorPS_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorPS f = taylorPS g := by
  ext n
  simp only [taylorPS, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]


noncomputable def E6Z : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℤ)

private theorem E6_qexpansion :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) E6Z := by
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

private theorem delta_qexpansion :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) := by
  have hd : AnalyticAt ℂ Dan 0 := Dan_diff.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have he : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 0] ((id : ℂ → ℂ) * Dan) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
    simpa [Dan, (D_hasSum q hq').tsum_eq] using (D_to_discriminant q hq').symm
  have hX : taylorPS (id : ℂ → ℂ) = PowerSeries.X := by
    ext n
    cases n with
    | zero => simp [taylorPS]
    | succ n =>
      cases n with
      | zero => simp [taylorPS]
      | succ n => simp [taylorPS, iteratedDeriv_succ', PowerSeries.coeff_X]
  have hh := taylorPS_congr he
  rw [taylorPS_mul analyticAt_id hd, hX, Dan_taylor] at hh
  rw [map_mul, PowerSeries.map_X, ← hh]
  rfl

theorem E4_cube_sub_E6Z_sq :
    E4 ^ 3 - E6Z ^ 2 = 1728 * (PowerSeries.X * D) := by
  have he : (⇑(E₄.pow 3) : ℍ → ℂ) - ⇑(E₆.pow 2) =
      (1728 : ℂ) • (⇑CuspForm.discriminant : ℍ → ℂ) := by
    funext z
    have hz := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
    simp only [ModularForm.coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    change E₄ z ^ 3 - E₆ z ^ 2 = 1728 * ModularForm.discriminant z
    linear_combination -1728 * hz
  have h := congrArg (qExpansion 1) he
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ CuspForm.discriminant,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at h
  have h4 : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4 := by
    ext n
    simpa using E4_analytic_coeff n
  change _ = (1728 : ℂ) • qExpansion 1 ModularForm.discriminant at h
  rw [h4, E6_qexpansion, delta_qexpansion, Algebra.smul_def] at h
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
  simpa only [map_sub, map_pow, map_mul, map_ofNat, map_natCast] using h

#print axioms E4_cube_sub_E6Z_sq

noncomputable def E12Z : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 691 else 65520 * (ArithmeticFunction.sigma 11 n : ℤ)

private theorem E12_qexpansion :
    (691 : ℂ) • qExpansion 1 (ModularForm.E (k := 12) (by decide)) =
      PowerSeries.map (Int.castRingHom ℂ) E12Z := by
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map, Int.coe_castRingHom,
    E_qExpansion_coeff (k := 12) (by decide) ⟨6, rfl⟩]
  have hb : bernoulli 12 = -691 / 2730 := by decide +kernel
  by_cases hn : n = 0
  · subst n
    simp [E12Z]
  · simp only [E12Z, PowerSeries.coeff_mk, if_neg hn, hb]
    push_cast
    ring

open MatrixGroups in
theorem E12Z_eq_E4_cube_sub_delta :
    E12Z = 691 * E4 ^ 3 - 432000 * (PowerSeries.X * D) := by
  let e : ModularForm 𝒮ℒ 12 := ModularForm.E (k := 12) (by decide)
  let e4c : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let f : ModularForm 𝒮ℒ 12 := (691 : ℂ) • e4c - (691 : ℂ) • e
  have hq : qExpansion 1 f =
      (691 : ℂ) • (qExpansion 1 E₄)^3 - PowerSeries.map (Int.castRingHom ℂ) E12Z := by
    change qExpansion 1 ((⇑((691 : ℂ) • e4c) : ℍ → ℂ) -
        ⇑((691 : ℂ) • e)) = _
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
      ((691 : ℂ) • e4c) ((691 : ℂ) • e)]
    simp only [FunLike.coe_smul]
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ e4c,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ e]
    unfold e4c e
    rw [ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, E12_qexpansion]
  have hE40 : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hq, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hM : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) E12Z) = 691 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      simp [E12Z]
    simp [hM, hE40]
  have h1 : (qExpansion 1 f).coeff 1 = 432000 := by
    rw [hq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_one_pow, hE40,
      ModularForm.E₄_qExpansion_coeff_one, PowerSeries.coeff_map]
    norm_num [E12Z, ArithmeticFunction.sigma_one]
  let g := ModularForm.toCuspForm f h0
  obtain ⟨c,hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hcoe : (⇑(c • CuspForm.discriminant) : ℍ → ℂ) = ⇑f :=
    congrArg (fun z : CuspForm 𝒮ℒ 12 => (z : ℍ → ℂ)) hc
  have he := congrArg (qExpansion 1) hcoe
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at he
  have hc' := congrArg (PowerSeries.coeff 1) he
  change PowerSeries.coeff 1 (c • qExpansion 1 ModularForm.discriminant) =
    (qExpansion 1 f).coeff 1 at hc'
  rw [PowerSeries.coeff_smul, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul,
    mul_one, h1] at hc'
  change c • qExpansion 1 ModularForm.discriminant = qExpansion 1 f at he
  have h4 : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4 := by
    ext n
    simpa using E4_analytic_coeff n
  rw [hc', hq, h4, delta_qexpansion, Algebra.smul_def, Algebra.smul_def] at he
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
  simp only [map_sub, map_pow, map_mul, map_ofNat]
  simp only [map_mul, map_ofNat] at he
  linear_combination he

#print axioms E12Z_eq_E4_cube_sub_delta

end OMA.S_oeis_a000521

end

section


namespace A000521GaussianIntPrimePowers
open Finset

theorem norm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by
  simp [Zsqrtd.norm_def,pow_two]

noncomputable def normRepSet (N : ℕ) : Finset GaussianInt := by
  classical
  exact ((Icc (-(N : ℤ)) (N : ℤ) ×ˢ Icc (-(N : ℤ)) (N : ℤ)).image
    (fun p => (⟨p.1,p.2⟩ : GaussianInt))).filter (fun z => z.norm = N)

theorem mem_normRepSet {N : ℕ} {z : GaussianInt} :
    z ∈ normRepSet N ↔ z.norm = (N : ℤ) := by
  classical
  rw [normRepSet,mem_filter]
  constructor
  · exact And.right
  · intro hn
    refine ⟨mem_image.mpr ?_,hn⟩
    have h : (N : ℤ) ≤ (N : ℤ)^2 :=
      Int.le_self_sq _
    have hr : - (N : ℤ) ≤ z.re ∧ z.re ≤ N :=
      abs_le_of_sq_le_sq' (by nlinarith [norm_eq_sq_add_sq z, sq_nonneg z.im]) (by positivity)
    have hi : - (N : ℤ) ≤ z.im ∧ z.im ≤ N :=
      abs_le_of_sq_le_sq' (by nlinarith [norm_eq_sq_add_sq z, sq_nonneg z.re]) (by positivity)
    exact ⟨(z.re,z.im),mem_product.mpr ⟨mem_Icc.mpr hr,mem_Icc.mpr hi⟩,by cases z; rfl⟩

private def gi : GaussianInt := ⟨0,1⟩

private theorem norm_one_cases {z : GaussianInt} (hz : z.norm = 1) :
    z = 1 ∨ z = -1 ∨ z = gi ∨ z = -gi := by
  have h := (norm_eq_sq_add_sq z).symm.trans hz
  have hr := abs_le_of_sq_le_sq' (a:=z.re) (b:=1) (by nlinarith [sq_nonneg z.im]) (by decide)
  have hi := abs_le_of_sq_le_sq' (a:=z.im) (b:=1) (by nlinarith [sq_nonneg z.re]) (by decide)
  rcases (by omega : z.re = -1 ∨ z.re = 0 ∨ z.re = 1) with r | r | r <;>
    rcases (by omega : z.im = -1 ∨ z.im = 0 ∨ z.im = 1) with i | i | i
  all_goals rw [r,i] at h
  all_goals try (norm_num at h)
  · exact Or.inr (Or.inl (Zsqrtd.ext r i))
  · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext r i)))
  · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext r i)))
  · exact Or.inl (Zsqrtd.ext r i)

theorem normRepSet_card_one : (normRepSet 1).card = 4 := by
  classical
  have h : normRepSet 1 = ({1,-1,gi,-gi} : Finset GaussianInt) := by
    ext z
    rw [mem_normRepSet]
    simp only [Nat.cast_one,mem_insert,mem_singleton]
    exact ⟨norm_one_cases,by rintro (rfl|rfl|rfl|rfl) <;> decide⟩
  rw [h]
  decide

/-- Nonassociation needs the norm to be an odd *prime*, not merely odd. -/
theorem not_associated_star_of_prime_norm {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {z : GaussianInt} (hz : z.norm = (p : ℤ)) : ¬ Associated z (star z) := by
  rintro ⟨u,hu⟩
  have hu1 : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr (Units.isUnit u)
  have hn := (norm_eq_sq_add_sq z).symm.trans hz
  have hnsq : ¬IsSquare (p : ℤ) := fun h =>
    hp.prime.not_isSquare (Int.isSquare_natCast_iff.mp h)
  have hnp : ¬ Even (p : ℤ) := by
    obtain ⟨q,hq⟩ := hpodd
    rintro ⟨k,hk⟩
    omega
  have hr := congrArg Zsqrtd.re hu
  have hi := congrArg Zsqrtd.im hu
  rcases norm_one_cases hu1 with h|h|h|h
  · rw [h,mul_one] at hi
    have hi0 : z.im = 0 := by simp only [Zsqrtd.im_star] at hi; omega
    apply hnsq
    refine ⟨z.re,?_⟩
    simpa [hi0,pow_two] using hn.symm
  · rw [h,mul_neg_one] at hr
    have hr0 : z.re = 0 := by simp at hr; omega
    apply hnsq
    refine ⟨z.im,?_⟩
    simpa [hr0,pow_two] using hn.symm
  · rw [h] at hr
    have hxy : -z.im = z.re := by simpa [gi,Zsqrtd.re_mul] using hr
    apply hnp
    refine ⟨z.im^2,?_⟩
    rw [← hxy] at hn
    nlinarith
  · rw [h,mul_neg] at hr
    have hxy : z.im = z.re := by simpa [gi,Zsqrtd.re_mul] using hr
    apply hnp
    refine ⟨z.im^2,?_⟩
    rw [← hxy] at hn
    nlinarith

def chi4SumInt (N : ℕ) : ℤ := ∑ d ∈ N.divisors, ZMod.χ₄ (d : ZMod 4)

private theorem cast_prime_dvd_of_dvd_norm {p : ℕ} {z : GaussianInt}
    (hp : Prime (p : GaussianInt)) (h : (p : GaussianInt) ∣ (z.norm : GaussianInt)) :
    (p : GaussianInt) ∣ z := by
  rw [Zsqrtd.norm_eq_mul_conj] at h
  rcases hp.dvd_or_dvd h with h | ⟨w,hw⟩
  · exact h
  · refine ⟨star w,?_⟩
    have hh := congrArg star hw
    simpa [star_mul,mul_comm] using hh

theorem normRepSet_card_inert_step {p : ℕ} (hp : p.Prime) (hp3 : p%4=3) (k : ℕ) :
    (normRepSet (p^(k+2))).card = (normRepSet (p^k)).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hpG : Prime (p : GaussianInt) :=
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
  have hpZ : (p : ℤ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  symm
  apply Finset.card_bij (fun w _ => (p : GaussianInt)*w)
  · intro w hw
    rw [mem_normRepSet] at hw ⊢
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast,hw]
    push_cast
    ring
  · intro v _ w _ h
    exact mul_left_cancel₀ hpG.ne_zero h
  · intro z hz
    rw [mem_normRepSet] at hz
    have hdiv : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by
      rw [hz]
      push_cast
      exact ⟨(p : GaussianInt)^(k+1),by ring⟩
    obtain ⟨w,rfl⟩ := cast_prime_dvd_of_dvd_norm hpG hdiv
    refine ⟨w,mem_normRepSet.mpr (mul_left_cancel₀ hpZ ?_),rfl⟩
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast] at hz
    simpa [pow_add,pow_two,mul_comm,mul_left_comm,mul_assoc] using hz

private theorem normRepSet_inert_one {p : ℕ} (hp : p.Prime) (hp3 : p%4=3) :
    normRepSet p = ∅ := by
  let : Fact p.Prime := ⟨hp⟩
  have hpG : Prime (p : GaussianInt) :=
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  rw [mem_normRepSet] at hz
  have hd : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by simp [hz]
  obtain ⟨w,rfl⟩ := cast_prime_dvd_of_dvd_norm hpG hd
  rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast] at hz
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have he : (p : ℤ)*((p : ℤ)*w.norm) = (p : ℤ)*1 := by
    simpa [mul_assoc] using hz
  have h := mul_left_cancel₀ hpos.ne' he
  have hn := GaussianInt.norm_nonneg w
  by_cases hw : w.norm = 0
  · simp [hw] at h
  · have hge : 1 ≤ w.norm := by omega
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ) - 2 by omega) (show 0 ≤ w.norm - 1 by omega)]

private theorem inert_card_values {p : ℕ} (hp : p.Prime) (hp3 : p%4=3) (k : ℕ) :
    (normRepSet (p^k)).card = if Even k then 4 else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using normRepSet_card_one
    | 1 => simp [normRepSet_inert_one hp hp3]
    | k+2 =>
      rw [normRepSet_card_inert_step hp hp3,ih k (by omega)]
      have h : Even (k+2) ↔ Even k := by
        constructor <;> rintro ⟨m,hm⟩
        · exact ⟨m-1,by omega⟩
        · exact ⟨m+1,by omega⟩
      simp only [h]

private theorem alt_sum (k : ℕ) :
    (∑ j ∈ range (k+1), (-1 : ℤ)^j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd k with h | h
    · have h' : Odd (k+1) := by
        obtain ⟨m,hm⟩ := h
        exact ⟨m,by omega⟩
      rw [if_pos h,if_neg (Nat.not_even_iff_odd.mpr h'),h'.neg_one_pow]
      decide
    · have h' : Even (k+1) := by
        obtain ⟨m,hm⟩ := h
        exact ⟨m+1,by omega⟩
      rw [if_neg (Nat.not_even_iff_odd.mpr h),if_pos h',(show (-1 : ℤ)^(k+1) = 1 from h'.neg_one_pow)]
      decide

theorem normRepSet_card_prime_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p%4=3) (k : ℕ) :
    ((normRepSet (p^k)).card : ℤ) = 4 * chi4SumInt (p^k) := by
  rw [chi4SumInt,Nat.sum_divisors_prime_pow hp]
  simp_rw [Nat.cast_pow,map_pow,ZMod.χ₄_nat_three_mod_four hp3]
  rw [alt_sum,inert_card_values hp hp3]
  split <;> norm_num

end A000521GaussianIntPrimePowers


namespace A000521GaussianIntSplitPrime
open Finset A000521GaussianIntPrimePowers

theorem prime_of_norm_prime {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hπ : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_,?_⟩
  · intro hu
    have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) π).mpr hu
    exact hp.ne_one (by exact_mod_cast hπ.symm.trans h1)
  · intro a b hab
    have hn : a.norm*b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul,← hab,hπ]
    have ha := GaussianInt.norm_nonneg a
    have hb := GaussianInt.norm_nonneg b
    have hnat : a.norm.toNat*b.norm.toNat = p := by
      exact_mod_cast (show ((a.norm.toNat : ℕ) : ℤ)*((b.norm.toNat : ℕ) : ℤ) = p by
        simpa only [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] using hn)
    rcases ((Nat.dvd_prime hp).mp ⟨_,hnat.symm⟩) with ha1 | hap
    · exact Or.inl ((Zsqrtd.norm_eq_one_iff' (by decide) a).mp (by omega))
    · have hmul : p*b.norm.toNat = p*1 := by simpa [hap] using hnat
      have hb1 : b.norm.toNat = 1 := Nat.eq_of_mul_eq_mul_left hp.pos hmul
      exact Or.inr ((Zsqrtd.norm_eq_one_iff' (by decide) b).mp (by omega))

theorem exists_gaussian_prime_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p%4=1) :
    ∃ π : GaussianInt, Prime π ∧ Prime (star π) ∧ π.norm = (p : ℤ) ∧
      (p : GaussianInt) = π*star π ∧ ¬ Associated π (star π) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨a,b⟩
  have hn : π.norm = (p : ℤ) := by
    rw [norm_eq_sq_add_sq]
    change (a : ℤ)^2+(b : ℤ)^2=p
    exact_mod_cast hab
  have hone : (p : GaussianInt) = π*star π := by
    simpa [hn] using Zsqrtd.norm_eq_mul_conj π
  exact ⟨π,prime_of_norm_prime hp hn,prime_of_norm_prime hp ((Zsqrtd.norm_conj π).trans hn),
    hn,hone,not_associated_star_of_prime_norm hp (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hp1)) hn⟩

private theorem eq_of_unit_factorizations {π : GaussianInt} (hp : Prime π)
    (hs : Prime (star π)) (hna : ¬ Associated π (star π)) {u v : GaussianInt}
    (hu : IsUnit u) (hv : IsUnit v) {k a b : ℕ}
    (heq : u*π^a*(star π)^(k-a) = v*π^b*(star π)^(k-b)) :
    u = v ∧ a=b := by
  have cannot {a b : ℕ} {u v : GaussianInt} (hu : IsUnit u) (hab : a<b)
      (heq : u*π^a*(star π)^(k-a) = v*π^b*(star π)^(k-b)) : False := by
    have hb : π^b = π^a*π^(b-a) := by rw [←pow_add,Nat.add_sub_of_le hab.le]
    have he : u*(star π)^(k-a) = v*π^(b-a)*(star π)^(k-b) := by
      apply mul_left_cancel₀ (pow_ne_zero a hp.ne_zero)
      calc
        _ = u*π^a*(star π)^(k-a) := by ring
        _ = v*π^b*(star π)^(k-b) := heq
        _ = _ := by rw [hb]; ring
    have hd : π ∣ u*(star π)^(k-a) := by
      rw [he,show b-a=(b-a-1)+1 by omega,pow_succ]
      exact ⟨v*π^(b-a-1)*(star π)^(k-b),by ring⟩
    rcases hp.dvd_or_dvd hd with hd | hd
    · exact hp.not_isUnit (isUnit_of_dvd_unit hd hu)
    · exact hna (hp.associated_of_dvd hs (hp.dvd_of_dvd_pow hd))
  have hab : a=b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (cannot hu h heq).elim
    · exact h
    · exact (cannot hv h heq.symm).elim
  subst b
  refine ⟨mul_right_cancel₀ (mul_ne_zero (pow_ne_zero a hp.ne_zero)
    (pow_ne_zero (k-a) hs.ne_zero)) ?_,rfl⟩
  simpa only [mul_assoc] using heq

theorem eq_of_unit_mul_prime_pow_eq {π : GaussianInt} (hp : Prime π) (hs : Prime (star π))
    (hna : ¬ Associated π (star π)) {u v : GaussianIntˣ} {k a b : ℕ}
    (heq : (u : GaussianInt)*π^a*(star π)^(k-a) = (v : GaussianInt)*π^b*(star π)^(k-b)) :
    u=v ∧ a=b := by
  obtain ⟨h,h'⟩ := eq_of_unit_factorizations hp hs hna u.isUnit v.isUnit heq
  exact ⟨Units.ext h,h'⟩

end A000521GaussianIntSplitPrime

namespace A000521GaussianIntSplitPrime
open Finset A000521GaussianIntPrimePowers

private theorem norm_power (z : GaussianInt) (k : ℕ) : (z^k).norm = z.norm^k :=
  Zsqrtd.normMonoidHom.map_pow z k

private theorem norm_complement {p k : ℕ} (hp : p.Prime) {π w : GaussianInt}
    (hn : π.norm = (p : ℤ)) (h : (π*w).norm = ((p^(k+1) : ℕ) : ℤ)) :
    w.norm = ((p^k : ℕ) : ℤ) := by
  rw [Zsqrtd.norm_mul,hn] at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ hp0
  calc
    _ = ((p^(k+1) : ℕ) : ℤ) := h
    _ = _ := by push_cast; rw [pow_succ, mul_comm]

/-- Existence of the split-prime normal form, by peeling off one prime at a time. -/
theorem split_normal_form {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hπ : Prime π) (hn : π.norm = (p : ℤ)) (hm : (p : GaussianInt) = π*star π)
    (k : ℕ) {z : GaussianInt} (hz : z.norm = ((p^k : ℕ) : ℤ)) :
    ∃ (u : GaussianInt) (a : ℕ), u.norm=1 ∧ a≤k ∧ z=u*π^a*(star π)^(k-a) := by
  induction k generalizing z with
  | zero =>
    exact ⟨z,0,by simpa using hz,le_rfl,by simp⟩
  | succ k ih =>
    have hd : π ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj,hz,Nat.cast_pow,Int.cast_pow,Int.cast_natCast,hm,pow_succ]
      exact ⟨(π*star π)^k*star π,by ring⟩
    rcases hπ.dvd_or_dvd hd with ⟨w,hw⟩ | ⟨w,hw⟩
    · obtain ⟨u,a,hu,ha,he⟩ := ih (z := w) (norm_complement hp hn (by rwa [← hw]))
      refine ⟨u,a+1,hu,by omega,?_⟩
      rw [hw,he,show k+1-(a+1)=k-a by omega,pow_succ π a]
      ring
    · have hzw : z = star π * star w := by simpa [star_mul,mul_comm] using congrArg star hw
      have hstar : (star π).norm = (p : ℤ) := (Zsqrtd.norm_conj π).trans hn
      obtain ⟨u,a,hu,ha,he⟩ :=
        ih (z := star w) (norm_complement hp hstar (by rwa [← hzw]))
      refine ⟨u,a,hu,by omega,?_⟩
      rw [hzw,he,show k+1-a=(k-a)+1 by omega,pow_succ (star π) (k-a)]
      ring

theorem normRepSet_card_split {p : ℕ} (hp : p.Prime) (hp1 : p%4=1) (k : ℕ) :
    (normRepSet (p^k)).card = 4*(k+1) := by
  obtain ⟨π,hπ,hs,hn,hm,hna⟩ := exists_gaussian_prime_of_mod_four_eq_one hp hp1
  have hstar : (star π).norm = (p : ℤ) := (Zsqrtd.norm_conj π).trans hn
  rw [← normRepSet_card_one,← card_range (k+1),← card_product]
  symm
  apply card_bij (fun q _ => q.1*π^q.2*(star π)^(k-q.2))
  · intro q hq
    have hu := mem_normRepSet.mp (mem_product.mp hq).1
    have ha := mem_range.mp (mem_product.mp hq).2
    rw [mem_normRepSet,Zsqrtd.norm_mul,Zsqrtd.norm_mul,norm_power,norm_power,hu,
      Nat.cast_one,hn,hstar,one_mul,←pow_add,Nat.add_sub_of_le (by omega),Nat.cast_pow]
  · intro u hu v hv he
    have hu0 := (Zsqrtd.norm_eq_one_iff' (by decide) u.1).mp (by
      simpa using mem_normRepSet.mp (mem_product.mp hu).1)
    have hv0 := (Zsqrtd.norm_eq_one_iff' (by decide) v.1).mp (by
      simpa using mem_normRepSet.mp (mem_product.mp hv).1)
    exact Prod.ext_iff.mpr (eq_of_unit_factorizations hπ hs hna hu0 hv0 he)
  · intro z hz
    obtain ⟨u,a,hu,ha,he⟩ := split_normal_form hp hπ hn hm k (mem_normRepSet.mp hz)
    exact ⟨(u,a),mem_product.mpr ⟨mem_normRepSet.mpr (by simpa using hu),
      mem_range.mpr (by omega)⟩,he.symm⟩

theorem normRepSet_card_prime_mod_one {p : ℕ} (hp : p.Prime) (hp1 : p%4=1) (k : ℕ) :
    ((normRepSet (p^k)).card : ℤ) = 4*chi4SumInt (p^k) := by
  rw [chi4SumInt,Nat.sum_divisors_prime_pow hp,normRepSet_card_split hp hp1]
  simp_rw [Nat.cast_pow,map_pow,ZMod.χ₄_nat_one_mod_four hp1,one_pow]
  simp

theorem normRepSet_card_odd_prime_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ((normRepSet (p^k)).card : ℤ) = 4*chi4SumInt (p^k) := by
  obtain ⟨a,ha⟩ := ho
  rcases (by omega : p%4=1 ∨ p%4=3) with h | h
  · exact normRepSet_card_prime_mod_one hp h k
  · exact normRepSet_card_prime_mod_three hp h k

end A000521GaussianIntSplitPrime

namespace A000521TwoSquaresComplete
open Finset A000521GaussianIntPrimePowers A000521GaussianIntSplitPrime
open ArithmeticFunction

theorem dvd_nat_norm {N : ℕ} {z : GaussianInt} (hz : z.norm = (N : ℤ)) :
    z ∣ (N : GaussianInt) :=
  ⟨star z, by simpa [hz] using Zsqrtd.norm_eq_mul_conj z⟩

theorem isCoprime_of_coprime_norm {a b : ℕ} (hab : Nat.Coprime a b)
    {x y : GaussianInt} (hx : x.norm = (a : ℤ)) (hy : y.norm = (b : ℤ)) :
    IsCoprime x y := by
  have h : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
    simpa using ((Nat.isCoprime_iff_coprime.mpr hab).map (Int.castRingHom GaussianInt))
  exact (h.of_isCoprime_of_dvd_left (dvd_nat_norm hx)).of_isCoprime_of_dvd_right (dvd_nat_norm hy)

private theorem norm_toNat_mul (x y : GaussianInt) :
    (x*y).norm.toNat=x.norm.toNat*y.norm.toNat := by
  rw [Zsqrtd.norm_mul,Int.toNat_mul (GaussianInt.norm_nonneg x) (GaussianInt.norm_nonneg y)]

private theorem norm_toNat_dvd {x y : GaussianInt} (h : x ∣ y) :
    x.norm.toNat ∣ y.norm.toNat := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u.norm.toNat,norm_toNat_mul _ _⟩

private theorem toNat_norm_natCast (a : ℕ) : (a : GaussianInt).norm.toNat = a*a := by
  rw [Zsqrtd.norm_natCast]
  rw [←Nat.cast_mul,Int.toNat_natCast]

theorem exists_norm_factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    {z : GaussianInt} (hz : z.norm = ((a*b : ℕ) : ℤ)) :
    ∃ x y : GaussianInt, x.norm = (a : ℤ) ∧ y.norm = (b : ℤ) ∧ z=x*y := by
  have hd : z ∣ (a : GaussianInt)*(b : GaussianInt) := by
    simpa only [Nat.cast_mul] using dvd_nat_norm hz
  obtain ⟨x,y,hxa,hyb,hzxy⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  let A := x.norm.toNat
  let B := y.norm.toNat
  have hem : A*B=a*b := by
    rw [← norm_toNat_mul,← hzxy,hz,Int.toNat_natCast]
  have hA2 := norm_toNat_dvd hxa
  have hB2 := norm_toNat_dvd hyb
  rw [toNat_norm_natCast] at hA2 hB2
  have hdA : A ∣ a := by
    have h := Nat.dvd_gcd hA2 (show A ∣ a*b from ⟨B,hem.symm⟩)
    rwa [Nat.gcd_mul_left,hab.gcd_eq_one,mul_one] at h
  have hdB : B ∣ b := by
    have h := Nat.dvd_gcd hB2 (show B ∣ b*a from ⟨A,by rw [mul_comm b a,←hem,mul_comm A B]⟩)
    rwa [Nat.gcd_mul_left,hab.symm.gcd_eq_one,mul_one] at h
  obtain ⟨r,hr⟩ := hdA
  obtain ⟨s,hs⟩ := hdB
  have hpos : 0 < A*B := by simpa only [hem] using Nat.mul_pos ha hb
  have he : (A*B)*(r*s)=(A*B)*1 := by
    calc
      _ = (A*r)*(B*s) := by ring
      _ = a*b := by rw [←hr,←hs]
      _ = _ := by rw [hem,mul_one]
  have hrs := Nat.eq_of_mul_eq_mul_left hpos he
  have hr1 : r=1 := Nat.dvd_one.mp ⟨s,hrs.symm⟩
  have hs1 : s=1 := by simpa [hr1] using hrs
  have heA : A=a := by simpa only [hr1,mul_one] using hr.symm
  have heB : B=b := by simpa only [hs1,mul_one] using hs.symm
  refine ⟨x,y,?_,?_,hzxy⟩
  · have h := congrArg (fun n : ℕ => (n : ℤ)) heA
    simpa only [A,Int.toNat_of_nonneg (GaussianInt.norm_nonneg x)] using h
  · have h := congrArg (fun n : ℕ => (n : ℤ)) heB
    simpa only [B,Int.toNat_of_nonneg (GaussianInt.norm_nonneg y)] using h

private theorem nonzero_of_pos_norm {a : ℕ} (ha : 0 < a) {z : GaussianInt}
    (hz : z.norm = (a : ℤ)) : z ≠ 0 := by
  rintro rfl
  have : (0 : ℤ) < a := by exact_mod_cast ha
  simp at hz
  omega

private theorem norm_one_mul_star {u : GaussianInt} (h : u.norm = 1) : u*star u=1 := by
  simpa only [h,Int.cast_one] using (Zsqrtd.norm_eq_mul_conj u).symm

private theorem card_norm_fiber {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    {z : GaussianInt} (hz : z ∈ normRepSet (a*b)) :
    ((normRepSet a ×ˢ normRepSet b).filter
      (fun q : GaussianInt × GaussianInt => q.1*q.2=z)).card = 4 := by
  classical
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_norm_factorization ha hb hab (mem_normRepSet.mp hz)
  have hx0 := nonzero_of_pos_norm ha hx
  rw [←normRepSet_card_one]
  symm
  apply card_bij (fun u _ => (x*u,star u*y))
  · intro u hu
    have hu1 : u.norm=1 := by simpa using mem_normRepSet.mp hu
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_normRepSet.mpr ?_,mem_normRepSet.mpr ?_⟩,?_⟩
    · rw [Zsqrtd.norm_mul,hx,hu1,mul_one]
    · rw [Zsqrtd.norm_mul,Zsqrtd.norm_conj,hu1,hy,one_mul]
    · change (x*u)*(star u*y)=z
      calc
        _ = x*(u*star u)*y := by ring
        _ = _ := by rw [norm_one_mul_star hu1,mul_one,← hxy]
  · intro u _ v _ h
    exact mul_left_cancel₀ hx0 (congrArg Prod.fst h)
  · rintro ⟨v,w⟩ hmem
    obtain ⟨hm,hvw⟩ := mem_filter.mp hmem
    obtain ⟨hv,hw⟩ := mem_product.mp hm
    have hvn := mem_normRepSet.mp hv
    have hwn := mem_normRepSet.mp hw
    have hdiv : x ∣ v*w := ⟨y, hvw.trans hxy⟩
    obtain ⟨u,hu⟩ := (isCoprime_of_coprime_norm hab hx hwn).dvd_of_dvd_mul_right hdiv
    have hu1 : u.norm=1 := by
      have h := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul,hvn,hx] at h
      have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
      exact mul_left_cancel₀ ha0 (by simpa only [mul_one] using h.symm)
    have hyy : u*w=y := by
      apply mul_left_cancel₀ hx0
      calc
        _ = v*w := by rw [hu,mul_assoc]
        _ = x*y := hvw.trans hxy
    have hew : star u*y=w := by
      rw [←hyy,←mul_assoc,mul_comm (star u) u,norm_one_mul_star hu1,one_mul]
    exact ⟨u,mem_normRepSet.mpr (by simpa using hu1),Prod.ext hu.symm hew⟩

theorem normRepSet_card_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (normRepSet a).card*(normRepSet b).card=4*(normRepSet (a*b)).card := by
  classical
  let f (q : GaussianInt × GaussianInt) := q.1*q.2
  have hf : (↑(normRepSet a ×ˢ normRepSet b) : Set (GaussianInt × GaussianInt)).MapsTo
      f (↑(normRepSet (a*b)) : Set GaussianInt) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_product.mp hq
    apply mem_normRepSet.mpr
    change (q.1*q.2).norm = ((a*b : ℕ) : ℤ)
    rw [Zsqrtd.norm_mul,mem_normRepSet.mp h1,mem_normRepSet.mp h2,Nat.cast_mul]
  rw [←card_product,card_eq_sum_card_fiberwise hf]
  have h : (∑ z ∈ normRepSet (a*b), ((normRepSet a ×ˢ normRepSet b).filter
      (fun q => f q=z)).card) = ∑ _z ∈ normRepSet (a*b), (4 : ℕ) := by
    exact sum_congr rfl fun _ hz => card_norm_fiber ha hb hab hz
  rw [h]
  simp [mul_comm]

private def char4 : ArithmeticFunction ℤ :=
  ⟨fun n => ZMod.χ₄ (n : ZMod 4),by decide⟩

private theorem char4_mult : IsMultiplicative char4 := by
  constructor
  · decide
  · intro m n _
    change ZMod.χ₄ ((m*n : ℕ) : ZMod 4) =
      ZMod.χ₄ (m : ZMod 4)*ZMod.χ₄ (n : ZMod 4)
    simp only [Nat.cast_mul,map_mul]

private theorem chi4Sum_conv (n : ℕ) :
    chi4SumInt n = ((↑(ArithmeticFunction.zeta) : ArithmeticFunction ℤ) * char4) n := by
  exact (coe_zeta_mul_apply (f := char4) (x := n)).symm

theorem chi4SumInt_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    chi4SumInt (a*b)=chi4SumInt a*chi4SumInt b := by
  simp only [chi4Sum_conv]
  exact (isMultiplicative_zeta.natCast.mul char4_mult).map_mul_of_coprime hab

/-- Jacobi's representation formula for every odd natural number. -/
theorem normRepSet_card_odd {n : ℕ} (hn : Odd n) :
    ((normRepSet n).card : ℤ) = 4*chi4SumInt n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hpO : Odd p := by
      by_contra hpE
      exact (Nat.not_even_iff_odd.mpr hn)
        ((Nat.not_odd_iff_even.mp hpE).pow_of_ne_zero hk.ne')
    exact normRepSet_card_odd_prime_power hp hpO k
  | zero => simp at hn
  | one => rw [normRepSet_card_one]; decide
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp hn
    have he := congrArg (fun k : ℕ => (k : ℤ)) (normRepSet_card_mul
      (by omega : 0 < a) (by omega : 0 < b) hab)
    push_cast at he
    rw [iha hoa,ihb hob] at he
    rw [chi4SumInt_mul hab]
    nlinarith

end A000521TwoSquaresComplete



/-! A corrected 2-dissection of the A000521 Euler denominator modulo 32. -/
namespace A000521Mod32Denominator

open PowerSeries

private theorem lift_pow_two {R : Type*} [CommRing R] (a b w : R)
    (h : a = b + 2 * w) (m : ℕ) :
    ∃ z : R, a ^ (2 ^ m : ℕ) = b ^ (2 ^ m : ℕ) + (2 : R) ^ (m + 1) * z := by
  induction m with
  | zero => exact ⟨w, by simpa using h⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨b ^ (2 ^ m : ℕ) * z + (2 : R) ^ m * z ^ 2, ?_⟩
    rw [pow_succ (2 : ℕ) m, pow_mul a, pow_mul b, hz, pow_succ (2 : R) (m + 1),
      pow_succ (2 : R) m]
    ring

abbrev R32 := PowerSeries (ZMod 32)

theorem one_sub_pow32 (x : R32) :
    (1 - x) ^ 32 = (1 - x ^ 2) ^ 16 := by
  obtain ⟨z, hz⟩ := lift_pow_two ((1 - x) ^ 2) (1 - x ^ 2) (x ^ 2 - x) (by ring) 4
  change (((1 - x) ^ 2) ^ 16) = (1 - x ^ 2) ^ 16 + (2 : R32) ^ 5 * z at hz
  have h : (2 : R32) ^ 5 = 0 := by
    change C (2 : ZMod 32) ^ 5 = 0
    rw [← map_pow, show (2 : ZMod 32) ^ 5 = 0 by decide, map_zero]
  rw [h, zero_mul, add_zero, ← pow_mul] at hz
  exact hz

theorem false_frobenius_degree_two :
    coeff 2 ((1 - (X : R32)) ^ 32) = 16 ∧
      coeff 2 (1 - (X : R32) ^ 32) = 0 := by
  constructor
  · rw [one_sub_pow32]
    have h (m : ℕ) : ∃ U : R32, (1 - (X : R32) ^ 2) ^ m =
        1 - (m : R32) * X ^ 2 + X ^ 4 * U := by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨U, hU⟩ := ih
        refine ⟨(m : R32) + U * (1 - X ^ 2), ?_⟩
        rw [pow_succ, hU, Nat.cast_succ]
        ring
    obtain ⟨U, hU⟩ := h 16
    rw [hU, map_add, map_sub, coeff_one, coeff_X_pow_mul']
    have hC : (↑(16 : ℕ) : R32) = C (16 : ZMod 32) := (map_natCast C 16).symm
    rw [hC, coeff_C_mul]
    norm_num [coeff_X_pow]
    decide
  · simp [coeff_X_pow, coeff_one]

noncomputable def trunc (d e N : ℕ) : R32 :=
  ∏ k ∈ Finset.range N, (1 - X ^ ((k + 1) * d) : R32) ^ e

theorem trunc_mul (N : ℕ) : trunc 1 24 N * trunc 1 8 N = trunc 2 16 N := by
  unfold trunc
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp only [mul_one, ← pow_add]
  rw [one_sub_pow32, ← pow_mul]

private theorem factor_sub_one (x : R32) (e : ℕ) :
    ∃ U : R32, (1 - x) ^ e = 1 + x * U := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U - 1 - x * U, ?_⟩
    rw [pow_succ, hU]
    ring

private theorem trunc_step (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc d e (N + 1)) = coeff n (trunc d e N) := by
  obtain ⟨U, hU⟩ := factor_sub_one ((X : R32) ^ ((N + 1) * d)) e
  have hlt : n < (N + 1) * d := by
    calc
      n < N + 1 := by omega
      _ = (N + 1) * 1 := by simp
      _ ≤ (N + 1) * d := Nat.mul_le_mul_left _ (by omega)
  simp only [trunc, Finset.prod_range_succ, hU, mul_add, mul_one, map_add]
  rw [mul_left_comm, coeff_X_pow_mul', if_neg (by omega), add_zero]

noncomputable def full (d e : ℕ) : R32 := PowerSeries.mk fun n => coeff n (trunc d e n)

private theorem coeff_trunc_eq_full (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc d e N) = coeff n (full d e) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  clear hn
  induction k with
  | zero => simp [full]
  | succ k ih => rw [Nat.add_succ, trunc_step d e _ n hd (by omega), ih]

theorem full_mul : full 1 24 * full 1 8 = full 2 16 := by
  ext n
  have ht := congrArg (coeff n) (trunc_mul n)
  rw [coeff_mul] at ht ⊢
  rw [← coeff_trunc_eq_full 2 16 n n (by decide) le_rfl]
  rw [← ht]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_trunc_eq_full 1 24 n p.1 (by decide) (by omega),
    coeff_trunc_eq_full 1 8 n p.2 (by decide) (by omega)]

private theorem full_const (d e : ℕ) : constantCoeff (full d e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, full, coeff_mk, trunc, Finset.prod_range_zero]
  simp

/-- The integral Euler denominator in the OEIS A000521 definition. -/
noncomputable def D : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff n (∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24)

private theorem D_const : constantCoeff D = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk, Finset.prod_range_zero]
  simp

theorem D_mod32 : PowerSeries.map (Int.castRingHom (ZMod 32)) D = full 1 24 := by
  ext n
  rw [coeff_map, D, full, coeff_mk, coeff_mk, ← coeff_map, trunc, map_prod]
  simp only [map_pow, map_sub, map_one, map_X, mul_one]

theorem inv_denom_mod32 :
    PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1) =
      full 1 8 * invOfUnit (full 2 16) 1 := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 32))
  have hD : D * invOfUnit D 1 = 1 := mul_invOfUnit D 1 (by simpa using D_const)
  have hD' : f (invOfUnit D 1) * full 1 24 = 1 := by
    have h := congrArg f hD
    change f (D * invOfUnit D 1) = f 1 at h
    rw [map_mul, map_one, D_mod32] at h
    rwa [mul_comm] at h
  have hF : full 2 16 * invOfUnit (full 2 16) 1 = 1 :=
    mul_invOfUnit _ 1 (by simpa using full_const 2 16)
  change f (invOfUnit D 1) = full 1 8 * invOfUnit (full 2 16) 1
  calc
    _ = f (invOfUnit D 1) * (full 2 16 * invOfUnit (full 2 16) 1) := by rw [hF, mul_one]
    _ = (f (invOfUnit D 1) * full 1 24) * (full 1 8 * invOfUnit (full 2 16) 1) := by
      rw [← full_mul]
      ring
    _ = _ := by rw [hD', one_mul]

section Parity

variable {R : Type*} [CommRing R]

noncomputable def evenPart (P : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (2 * n) P

private noncomputable def oddPart (P : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (2 * n + 1) P

private theorem parity_split (P : PowerSeries R) :
    P = expand 2 (by decide) (evenPart P) + X * expand 2 (by decide) (oddPart P) := by
  ext n
  rw [← pow_one (X : PowerSeries R)]
  rw [map_add, coeff_X_pow_mul']
  simp only [coeff_expand, evenPart, oddPart, coeff_mk]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, show 2 * (n / 2) = n by omega]
    by_cases hz : n = 0
    · simp [hz]
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
  · rw [if_neg hn, if_pos (by omega), if_pos (by omega),
      show 2 * ((n - 1) / 2) + 1 = n by omega, zero_add]

theorem evenPart_mul_expand (P Q : PowerSeries R) :
    evenPart (P * expand 2 (by decide) Q) = evenPart P * Q := by
  let f := expand 2 (by decide) (R := R)
  have he :
      P * f Q = f (evenPart P * Q) + X * f (oddPart P * Q) := by
    rw [map_mul, map_mul, ← mul_assoc, ← add_mul, ← parity_split P]
  change evenPart (P * f Q) = _
  rw [he]
  ext n
  simp only [evenPart, coeff_mk, map_add]
  rw [← pow_one (X : PowerSeries R)]
  rw [coeff_expand_mul, coeff_X_pow_mul']
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_pos (by omega), coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

end Parity

private theorem trunc_expand_two (e N : ℕ) :
    trunc 2 e N = expand 2 (by decide) (trunc 1 e N) := by
  unfold trunc
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp [map_pow, map_sub, ← pow_mul, Nat.mul_comm]

theorem full_expand_two (e : ℕ) : full 2 e = expand 2 (by decide) (full 1 e) := by
  ext n
  rw [← coeff_trunc_eq_full 2 e n n (by decide) le_rfl, trunc_expand_two, coeff_expand, coeff_expand]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, if_pos hn, coeff_trunc_eq_full 1 e n (n / 2) (by decide) (by omega)]
  · simp [hn]

theorem inv_full_expand_two (e : ℕ) :
    invOfUnit (full 2 e) 1 = expand 2 (by decide) (invOfUnit (full 1 e) 1) := by
  let f := expand 2 (by decide) (R := ZMod 32)
  change invOfUnit (full 2 e) 1 = f (invOfUnit (full 1 e) 1)
  have hL : invOfUnit (full 2 e) 1 * full 2 e = 1 :=
    invOfUnit_mul _ _ (by simpa using full_const 2 e)
  have hR : full 2 e * f (invOfUnit (full 1 e) 1) = 1 := by
    rw [full_expand_two, ← map_mul, mul_invOfUnit, map_one]
    simpa using full_const 1 e
  calc
    _ = invOfUnit (full 2 e) 1 * (full 2 e * f (invOfUnit (full 1 e) 1)) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]

theorem inv_denom_mod32_evenPart :
    evenPart (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) =
      evenPart (full 1 8) * invOfUnit (full 1 16) 1 := by
  rw [inv_denom_mod32, inv_full_expand_two, evenPart_mul_expand]

theorem inv_denom_mod32_even_coeff (m : ℕ) :
    coeff (2 * m) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) =
      coeff m (evenPart (full 1 8) * invOfUnit (full 1 16) 1) :=
  by simpa only [evenPart, coeff_mk] using congrArg (coeff m) inv_denom_mod32_evenPart

theorem inv_denom_mod32_index_one_mod_eight {n : ℕ} (hn : n % 8 = 1) :
    let m := (n + 1) / 2
    m % 4 = 1 ∧
      coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) =
        coeff m (evenPart (full 1 8) * invOfUnit (full 1 16) 1) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  have h : 2 * ((n + 1) / 2) = n + 1 := by omega
  simpa only [h] using inv_denom_mod32_even_coeff ((n + 1) / 2)


noncomputable def theta4 : R32 :=
  PowerSeries.mk fun n =>
    if n = 0 then 1
    else if n.sqrt ^ 2 = n then 2 * (-1) ^ n.sqrt else 0

def GaussMod32 : Prop := full 1 1 ^ 2 = expand 2 (by decide) (full 1 1) * theta4

private theorem full_mul_exponents (e g : ℕ) :
    full 1 e * full 1 g = full 1 (e + g) := by
  ext n
  have ht : trunc 1 e n * trunc 1 g n = trunc 1 (e + g) n := by
    unfold trunc
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [pow_add]
  have hc := congrArg (coeff n) ht
  rw [coeff_mul] at hc ⊢
  rw [← coeff_trunc_eq_full 1 (e + g) n n (by decide) le_rfl, ← hc]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_trunc_eq_full 1 e n p.1 (by decide) (by omega),
    coeff_trunc_eq_full 1 g n p.2 (by decide) (by omega)]

private theorem full_pow (e : ℕ) : full 1 1 ^ e = full 1 e := by
  induction e with
  | zero => ext n; simp [full, trunc]
  | succ e ih => rw [pow_succ, ih, full_mul_exponents]

private theorem cancel_full_four :
    full 1 4 * invOfUnit (full 1 16) 1 = invOfUnit (full 1 12) 1 := by
  have h12 : full 1 12 * invOfUnit (full 1 12) 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using full_const 1 12)
  have h16 : full 1 16 * invOfUnit (full 1 16) 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using full_const 1 16)
  have h : full 1 4 * full 1 12 = full 1 16 := full_mul_exponents 4 12
  calc
    _ = (full 1 4 * invOfUnit (full 1 16) 1) *
        (full 1 12 * invOfUnit (full 1 12) 1) := by rw [h12, mul_one]
    _ = (full 1 4 * full 1 12) * invOfUnit (full 1 16) 1 *
        invOfUnit (full 1 12) 1 := by ring
    _ = _ := by rw [h, h16, one_mul]

theorem inv_denom_eq_theta4_pow4 (hGauss : GaussMod32) :
    PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1) =
      theta4 ^ 4 * expand 2 (by decide) (invOfUnit (full 1 12) 1) := by
  have he : full 1 8 = expand 2 (by decide) (full 1 4) * theta4 ^ 4 := by
    calc
      full 1 8 = (full 1 1) ^ 8 := (full_pow 8).symm
      _ = ((full 1 1) ^ 2) ^ 4 := by rw [← pow_mul]
      _ = _ := by
        rw [show full 1 1 ^ 2 = _ from hGauss, mul_pow, ← map_pow, full_pow]
  rw [inv_denom_mod32, he, inv_full_expand_two]
  rw [mul_comm (expand 2 (by decide) (full 1 4)) (theta4 ^ 4),
    mul_assoc, ← map_mul, cancel_full_four]

theorem inv_denom_even_coeff_theta4 (hGauss : GaussMod32) (m : ℕ) :
    coeff (2 * m) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) =
      coeff m (evenPart (theta4 ^ 4) * invOfUnit (full 1 12) 1) := by
  rw [inv_denom_eq_theta4_pow4 hGauss]
  simpa only [evenPart, coeff_mk] using
    congrArg (coeff m) (evenPart_mul_expand (theta4 ^ 4) (invOfUnit (full 1 12) 1))

theorem theta4_four_coeff_two : coeff 2 (theta4 ^ 4) = 24 := by
  have h0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} := by decide
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h2 : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ht0 : coeff 0 theta4 = 1 := by rw [theta4, coeff_mk]; decide
  have ht1 : coeff 1 theta4 = -2 := by rw [theta4, coeff_mk]; decide
  have ht2 : coeff 2 theta4 = 0 := by
    rw [theta4, coeff_mk]
    have hs : Nat.sqrt 2 = 1 := Nat.sqrt_add_eq' 1 (by decide : 1 ≤ 1 + 1)
    simp [hs]
  rw [show theta4 ^ 4 = theta4 * (theta4 * (theta4 * theta4)) by ring]
  simp [coeff_mul, h0, h1, h2, ht0, ht1, ht2]
  decide

end A000521Mod32Denominator



namespace A000521Mod32Denominator
open PowerSeries

private theorem full32_expand : full 1 32 = expand 2 (by decide) (full 1 16) := by
  rw [← full_expand_two]
  ext n
  simp only [full, coeff_mk, trunc, mul_one]
  apply congrArg (coeff n)
  apply Finset.prod_congr rfl
  intro k _
  rw [one_sub_pow32, ← pow_mul]

private theorem full_cancel (a b : ℕ) :
    full 1 a * invOfUnit (full 1 (a + b)) 1 = invOfUnit (full 1 b) 1 := by
  have ha : full 1 a * full 1 b = full 1 (a + b) := full_mul_exponents a b
  have hb : full 1 b * invOfUnit (full 1 b) 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using full_const 1 b)
  have hc : full 1 (a + b) * invOfUnit (full 1 (a + b)) 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using full_const 1 (a+b))
  calc
    _ = (full 1 a * invOfUnit (full 1 (a+b)) 1) *
        (full 1 b * invOfUnit (full 1 b) 1) := by rw [hb, mul_one]
    _ = (full 1 a * full 1 b) * invOfUnit (full 1 (a+b)) 1 *
        invOfUnit (full 1 b) 1 := by ring
    _ = _ := by rw [ha, hc, one_mul]

theorem G_eq_theta10 (hGauss : GaussMod32) :
    invOfUnit (full 1 12) 1 = theta4 ^ 10 * expand 2 (by decide) (invOfUnit (full 1 6) 1) := by
  have h20 : full 1 20 = expand 2 (by decide) (full 1 10) * theta4 ^ 10 := by
    calc
      full 1 20 = (full 1 1) ^ 20 := (full_pow 20).symm
      _ = ((full 1 1) ^ 2) ^ 10 := by rw [← pow_mul]
      _ = _ := by rw [show full 1 1 ^ 2 = _ from hGauss, mul_pow, ← map_pow, full_pow]
  have hi : invOfUnit (full 1 32) 1 =
      expand 2 (by decide) (invOfUnit (full 1 16) 1) := by
    rw [full32_expand, ← full_expand_two, inv_full_expand_two]
  calc
    _ = full 1 20 * invOfUnit (full 1 32) 1 := (full_cancel 20 12).symm
    _ = _ := by
      rw [h20, hi, mul_comm (expand 2 (by decide) (full 1 10)) (theta4 ^ 10),
        mul_assoc, ← map_mul]
      exact congrArg (fun P => theta4 ^ 10 * expand 2 (by decide) P) (full_cancel 10 6)

theorem tenth_power_mod32 (a b : R32) :
    (a - 2 * b) ^ 10 = a ^ 10 - 20 * a ^ 9 * b + 180 * a ^ 8 * b ^ 2 := by
  have h : (32 : R32) = 0 := by
    change C (32 : ZMod 32) = 0
    rw [show (32 : ZMod 32) = 0 by decide, map_zero]
  calc
    (a - 2*b)^10 =
      a^10 - 20*a^9*b + 180*a^8*b^2 + 32 *
        (-30*a^7*b^3 + 105*a^6*b^4 - 252*a^5*b^5 + 420*a^4*b^6 -
          480*a^3*b^7 + 360*a^2*b^8 - 160*a*b^9 + 32*b^10) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem odd_coeff_tenth_power (U V Q : R32) (r : ℕ) :
    coeff (2*r+1) (((expand 2 (by decide) U) - 2*X*(expand 2 (by decide) V))^10 *
      expand 2 (by decide) Q) = 12 * coeff r (U^9 * V * Q) := by
  let f := expand 2 (by decide) (R := ZMod 32)
  have h : (f U - 2*X*f V)^10 * f Q =
      f ((U^10 + 180*X*U^8*V^2)*Q) - 20*X*f (U^9*V*Q) := by
    rw [show f U - 2*X*f V = f U - 2*(X*f V) by ring, tenth_power_mod32]
    simp only [map_add, map_mul, map_pow, map_ofNat, f, expand_X]
    ring
  change coeff (2*r+1) ((f U - 2*X*f V)^10 * f Q) = _
  rw [h, map_sub, coeff_expand_of_not_dvd _ _ _ (by omega), zero_sub]
  have hc : (20 : R32) = C (20 : ZMod 32) := (map_natCast C 20).symm
  rw [mul_assoc, ← pow_one (X : R32), hc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show 2*r+1-1=2*r by omega, coeff_expand_mul]
  have hscalar : -(20 : ZMod 32) = 12 := by decide
  rw [← neg_mul, hscalar]

end A000521Mod32Denominator


namespace A000521Mod32Denominator
open PowerSeries
open scoped Classical

noncomputable def theta3 : R32 :=
  PowerSeries.mk fun n => if n = 0 then 1 else if n.sqrt ^ 2 = n then 2 else 0

noncomputable def psi32 : R32 :=
  PowerSeries.mk fun n => if ∃ k : ℕ, k*(k+1)/2 = n then 1 else 0

private theorem theta4_at_square {n k : ℕ} (hn : n = k^2) (h0 : n ≠ 0) :
    coeff n theta4 = 2 * (-1 : ZMod 32)^k := by
  rw [theta4, coeff_mk, if_neg h0, hn, Nat.sqrt_eq']
  simp

private theorem theta3_at_square {n k : ℕ} (hn : n = k^2) (h0 : n ≠ 0) :
    coeff n theta3 = (2 : ZMod 32) := by
  rw [theta3, coeff_mk, if_neg h0, hn, Nat.sqrt_eq']
  simp

private theorem theta4_at_nonsquare {n : ℕ} (h0 : n ≠ 0) (hn : ¬ IsSquare n) :
    coeff n theta4 = 0 := by
  rw [theta4, coeff_mk, if_neg h0, if_neg]
  intro h
  exact hn ⟨n.sqrt, by simpa [pow_two] using h.symm⟩

private theorem theta3_at_nonsquare {n : ℕ} (h0 : n ≠ 0) (hn : ¬ IsSquare n) :
    coeff n theta3 = 0 := by
  rw [theta3, coeff_mk, if_neg h0, if_neg]
  intro h
  exact hn ⟨n.sqrt, by simpa [pow_two] using h.symm⟩

private theorem odd_square_index (k : ℕ) :
    (2*k+1)^2 = 8 * (k*(k+1)/2) + 1 := by
  have he := (Nat.even_mul_succ_self k).two_dvd
  have hp : (2*k+1)^2 = 4*(k*(k+1))+1 := by ring
  omega

theorem theta4_dissection :
    theta4 = expand 4 (by decide) theta3 - 2*X*expand 8 (by decide) psi32 := by
  ext n
  rw [map_sub, coeff_expand, mul_assoc]
  change coeff n theta4 = _ - coeff n (C (2 : ZMod 32) * (X * expand 8 (by decide) psi32))
  rw [coeff_C_mul, ← pow_one (X : R32), coeff_X_pow_mul']
  by_cases hn : n = 0
  · subst n
    simp [theta4, theta3]
  rw [if_pos (by omega : 1 ≤ n), coeff_expand]
  by_cases h : IsSquare n
  · obtain ⟨v, hv⟩ := h
    have hv' : n = v^2 := by simpa [pow_two] using hv
    rw [theta4_at_square hv' hn]
    by_cases he : 2 ∣ v
    · obtain ⟨k, hk⟩ := he
      have hh : n = 4 * k^2 := by rw [hv', hk]; ring
      have hd : n / 4 = k^2 := by omega
      rw [if_pos ⟨k^2, hh⟩, if_neg (by omega : ¬ 8 ∣ n-1),
        theta3_at_square hd (by omega), hk, pow_mul,
        show (-1 : ZMod 32)^2 = 1 by decide, one_pow]
      ring
    · obtain ⟨k, hk⟩ : ∃ k, v = 2*k+1 := ⟨v/2, by omega⟩
      have hh : n = 8 * (k*(k+1)/2)+1 := by rw [hv', hk, odd_square_index]
      rw [if_neg (by omega : ¬ 4 ∣ n),
        if_pos (show 8 ∣ n-1 from ⟨k*(k+1)/2, by omega⟩), psi32, coeff_mk,
        if_pos ⟨k, by omega⟩, hk, pow_add, pow_mul,
        show (-1 : ZMod 32)^2 = 1 by decide, one_pow, pow_one]
      ring
  · rw [theta4_at_nonsquare hn h]
    have hA : (if 4 ∣ n then coeff (n/4) theta3 else 0) = 0 := by
      by_cases hd : 4 ∣ n
      · rw [if_pos hd]
        apply theta3_at_nonsquare (by omega)
        rintro ⟨k,hk⟩
        apply h
        have hprod : (2*k)*(2*k) = 4*(k*k) := by ring
        exact ⟨2*k, by omega⟩
      · rw [if_neg hd]
    have hB : (if 8 ∣ n-1 then coeff ((n-1)/8) psi32 else 0) = 0 := by
      by_cases hd : 8 ∣ n-1
      · rw [if_pos hd, psi32, coeff_mk, if_neg]
        rintro ⟨k, hk⟩
        apply h
        have hprod : (2*k+1)*(2*k+1) = 8*(k*(k+1)/2)+1 := by
          rw [← pow_two, odd_square_index]
        exact ⟨2*k+1, by omega⟩
      · rw [if_neg hd]
    rw [hA, hB]
    ring

theorem G_odd_coeff_theta10 (hGauss : GaussMod32) (r : ℕ) :
    coeff (2*r+1) (invOfUnit (full 1 12) 1) =
      12 * coeff r ((expand 2 (by decide) theta3)^9 * expand 4 (by decide) psi32 *
        invOfUnit (full 1 6) 1) := by
  rw [G_eq_theta10 hGauss]
  have hs : theta4 =
      expand 2 (by decide) (expand 2 (by decide) theta3) -
        2*X*expand 2 (by decide) (expand 4 (by decide) psi32) := by
    rw [← expand_mul, ← expand_mul]
    exact theta4_dissection
  rw [hs, odd_coeff_tenth_power]


theorem G_odd_eighth_theta10 (hGauss : GaussMod32) {s : ℕ} (hs : Odd s) :
    coeff ((s ^ 8 + 1) / 2) (invOfUnit (full 1 12) 1) =
      12 * coeff ((s ^ 8 - 1) / 4) ((expand 2 (by decide) theta3)^9 *
        expand 4 (by decide) psi32 * invOfUnit (full 1 6) 1) := by
  have hn : s ^ 8 % 8 = 1 := by
    have hh := Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have hf : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
    exact hf ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have he : (s ^ 8 + 1) / 2 = 2 * ((s ^ 8 - 1) / 4) + 1 := by omega
  rw [he, G_odd_coeff_theta10 hGauss]

end A000521Mod32Denominator



namespace A000521InnerMod8
open PowerSeries A000521Mod32Denominator

abbrev R8 := PowerSeries (ZMod 8)
def reduce8 : ZMod 32 →+* ZMod 8 := ZMod.castHom (by decide) _
noncomputable def F8 : R8 := PowerSeries.map reduce8 (full 1 1)
noncomputable def theta38 : R8 := PowerSeries.map reduce8 theta3
noncomputable def theta48 : R8 := PowerSeries.map reduce8 theta4
noncomputable def psi8 : R8 := PowerSeries.map reduce8 psi32

theorem one_add_two_mul_pow4 (W : R8) : (1 + 2 * W)^4 = 1 := by
  have h : (8 : R8) = 0 := by
    change C (8 : ZMod 8) = 0
    rw [show (8 : ZMod 8) = 0 by decide, map_zero]
  calc
    (1+2*W)^4 = 1 + 8*(W + 3*W^2 + 4*W^3 + 2*W^4) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

private noncomputable def M (sgn : ℕ → ZMod 8) : R8 :=
  PowerSeries.mk fun n => if n = 0 then 0 else if n.sqrt^2 = n then sgn n.sqrt else 0

private theorem theta38_form : theta38 = 1 + 2*M (fun _ => 1) := by
  ext n
  rw [theta38, coeff_map, theta3, coeff_mk, map_add, coeff_one]
  change _ = _ + coeff n (C (2 : ZMod 8) * M (fun _ => 1))
  rw [coeff_C_mul, M, coeff_mk]
  by_cases hn : n=0
  · simp [hn]
  · by_cases h : n.sqrt^2=n <;> simp [hn,h, show reduce8 (2 : ZMod 32) = 2 by decide]

private theorem theta48_form : theta48 = 1 + 2*M (fun k => (-1)^k) := by
  ext n
  rw [theta48, coeff_map, theta4, coeff_mk, map_add, coeff_one]
  change _ = _ + coeff n (C (2 : ZMod 8) * M (fun k => (-1)^k))
  rw [coeff_C_mul, M, coeff_mk]
  by_cases hn : n=0
  · simp [hn]
  · by_cases h : n.sqrt^2=n <;> simp [hn,h, show reduce8 (2 : ZMod 32) = 2 by decide]

theorem theta38_pow9 : theta38^9 = theta38 := by
  rw [theta38_form, show (9:ℕ) = 4*2+1 by decide, pow_add, pow_mul,
    one_add_two_mul_pow4, one_pow, pow_one, one_mul]

theorem theta48_pow4 : theta48^4 = 1 := by
  rw [theta48_form, one_add_two_mul_pow4]

private theorem F8_const : constantCoeff F8 = 1 := by
  rw [F8, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    A000521Mod32Denominator.full_const, map_one]

theorem Fminus6_mod8 (hGauss : GaussMod32) :
    PowerSeries.map reduce8 (invOfUnit (full 1 6) 1) =
      expand 2 (by decide) (invOfUnit (F8^3) 1) * theta48 := by
  let f := PowerSeries.map reduce8
  have hg := congrArg f (show full 1 1 ^ 2 = _ from hGauss)
  change f ((full 1 1)^2) = f (expand 2 (by decide) (full 1 1) * theta4) at hg
  rw [map_pow, map_mul, map_expand] at hg
  have hg' : F8^2 = expand 2 (by decide) F8 * theta48 := hg
  have h6 : f (full 1 6) = expand 2 (by decide) (F8^3) * theta48^3 := by
    rw [← A000521Mod32Denominator.full_pow 6, map_pow]
    change F8^6 = _
    rw [show F8^6 = (F8^2)^3 by rw [←pow_mul], hg', mul_pow, ← map_pow]
  have hL : f (invOfUnit (full 1 6) 1) * f (full 1 6) = 1 := by
    rw [← map_mul, invOfUnit_mul _ _ (by simpa using A000521Mod32Denominator.full_const 1 6), map_one]
  have hR : f (full 1 6) * (expand 2 (by decide) (invOfUnit (F8^3) 1) * theta48) = 1 := by
    rw [h6]
    calc
      _ = (expand 2 (by decide) (F8^3) * expand 2 (by decide) (invOfUnit (F8^3) 1)) *
          theta48^4 := by ring
      _ = _ := by
        rw [theta48_pow4, mul_one, ← map_mul, mul_invOfUnit _ _ (by simp [F8_const]), map_one]
  change f (invOfUnit (full 1 6) 1) = _
  calc
    _ = f (invOfUnit (full 1 6) 1) *
        (f (full 1 6) * (expand 2 (by decide) (invOfUnit (F8^3) 1) * theta48)) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]

private theorem theta48_dissection :
    theta48 = expand 4 (by decide) theta38 - 2*X*expand 8 (by decide) psi8 := by
  unfold theta48
  rw [theta4_dissection, map_sub, map_mul, map_mul, map_ofNat, map_X, map_expand, map_expand]
  rfl

theorem evenPart_theta48 : evenPart theta48 = expand 2 (by decide) theta38 := by
  have h4 : expand 4 (by decide) theta38 = expand 2 (by decide) (expand 2 (by decide) theta38) :=
    expand_mul 2 (by decide) 2 (by decide) theta38
  have h8 : expand 8 (by decide) psi8 = expand 2 (by decide) (expand 4 (by decide) psi8) :=
    expand_mul 2 (by decide) 4 (by decide) psi8
  rw [theta48_dissection, h4, h8]
  ext n
  simp only [evenPart, coeff_mk, map_sub, coeff_expand_mul]
  have hC : (2 : R8) = C (2 : ZMod 8) := (map_natCast C 2).symm
  rw [mul_assoc, hC, coeff_C_mul, ← pow_one (X : R8), coeff_X_pow_mul']
  by_cases hn : n=0
  · simp [hn]
  · have hz : coeff (2*n-1) (expand 2 (by decide) (expand 4 (by decide) psi8)) = 0 :=
      coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    rw [if_pos (by omega), hz, mul_zero, sub_zero]

theorem inner_even_coefficient_mod8 (hGauss : GaussMod32) (K : ℕ) :
    coeff (2*K) (PowerSeries.map reduce8
      ((expand 2 (by decide) theta3)^9 * expand 4 (by decide) psi32 *
        invOfUnit (full 1 6) 1)) =
      coeff K (theta38 * expand 2 (by decide) (psi8 * theta38) * invOfUnit (F8^3) 1) := by
  simp only [map_mul, map_pow, map_expand]
  change coeff (2*K) ((expand 2 (by decide) theta38)^9 * expand 4 (by decide) psi8 *
    PowerSeries.map reduce8 (invOfUnit (full 1 6) 1)) = _
  have h4 : expand 4 (by decide) psi8 = expand 2 (by decide) (expand 2 (by decide) psi8) :=
    expand_mul 2 (by decide) 2 (by decide) psi8
  rw [Fminus6_mod8 hGauss, ← map_pow, theta38_pow9, h4]
  let f := expand 2 (by decide) (R := ZMod 8)
  let H := invOfUnit (F8^3) 1
  have he : f theta38 * f (f psi8) * (f H * theta48) =
      theta48 * f (theta38 * f psi8 * H) := by simp only [map_mul]; ring
  change coeff (2*K) (f theta38 * f (f psi8) * (f H * theta48)) = _
  rw [he]
  have hh := evenPart_mul_expand theta48 (theta38 * f psi8 * H)
  rw [evenPart_theta48] at hh
  have hc := congrArg (coeff K) hh
  simp only [evenPart, coeff_mk] at hc
  rw [hc]
  apply congrArg (coeff K)
  change f theta38 * (theta38 * f psi8 * H) = theta38 * (f psi8 * f theta38) * H
  ring


theorem G_odd_eighth_eq12_iff_mod8 (hGauss : GaussMod32) {s : ℕ} (hs : Odd s) :
    coeff ((s ^ 8 + 1) / 2) (invOfUnit (full 1 12) 1) = 12 ↔
      coeff ((s ^ 8 - 1) / 8)
        (theta38 * expand 2 (by decide) (psi8 * theta38) * invOfUnit (F8^3) 1) = 1 := by
  have hn : s ^ 8 % 8 = 1 := by
    have hh := Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have hf : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
    exact hf ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have he : 2 * ((s ^ 8 - 1) / 8) = (s ^ 8 - 1) / 4 := by omega
  have hc := inner_even_coefficient_mod8 hGauss ((s ^ 8 - 1) / 8)
  rw [he, coeff_map] at hc
  rw [G_odd_eighth_theta10 hGauss hs]
  simp only [←hc]
  exact (by decide : ∀ x : ZMod 32, 12*x=12 ↔ reduce8 x=1) _

end A000521InnerMod8




namespace A000521InnerMod8
open PowerSeries A000521Mod32Denominator
local notation "E₂" => expand 2 (by decide) (R := ZMod 8)

/-- The triangular theta product identity, with its unit denominator cleared. -/
def TriangularProductMod8 : Prop := psi8 * F8 = (E₂ F8)^2

/-- The theta duplication identity used to combine the two triangular factors. -/
def ThetaDuplicationMod8 : Prop := theta38 * E₂ psi8 = psi8^2

theorem eighth_index_even {s : ℕ} (hs : Odd s) :
    (s^8-1)/8 = 2*((s^8-1)/16) := by
  have hn : s^8 % 16 = 1 := by
    have hh := Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have hf : ∀ x : Fin 16, x.val % 2 = 1 → x.val ^ 8 % 16 = 1 := by decide
    exact hf ⟨s % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  omega

theorem Gauss_reduced8 (hGauss : GaussMod32) :
    F8^2 = E₂ F8 * theta48 := by
  have hg := congrArg (PowerSeries.map reduce8)
    (show (full 1 1)^2 = _ from hGauss)
  rw [map_pow, map_mul, map_expand] at hg
  exact hg

theorem psi_sq_mul_inv_cube (hGauss : GaussMod32) (hPsi : TriangularProductMod8) :
    psi8^2 * invOfUnit (F8^3) 1 = F8^3 := by
  have hf : F8^8 = (E₂ F8)^4 := by
    calc
      _ = (F8^2)^4 := by ring
      _ = _ := by rw [Gauss_reduced8 hGauss, mul_pow, theta48_pow4, mul_one]
  have hi := invOfUnit_mul (F8^3) 1 (by simp [F8_const])
  have hj : psi8^2 * F8^2 = F8^8 := by
    calc
      _ = (psi8 * F8)^2 := by ring
      _ = _ := by rw [show psi8 * F8 = _ from hPsi, ← pow_mul, hf]
  have hk : F8^2 * (F8 * invOfUnit (F8^3) 1) = 1 := by
    calc
      _ = invOfUnit (F8^3) 1 * F8^3 := by ring
      _ = 1 := hi
  calc
    _ = (psi8^2 * invOfUnit (F8^3) 1) * (F8^2 * (F8 * invOfUnit (F8^3) 1)) := by
      rw [hk, mul_one]
    _ = (psi8^2 * F8^2) * (F8 * (invOfUnit (F8^3) 1)^2) := by ring
    _ = (invOfUnit (F8^3) 1 * F8^3)^2 * F8^3 := by rw [hj]; ring
    _ = _ := by rw [hi, one_pow, one_mul]

theorem inner_product_duplication (hDup : ThetaDuplicationMod8) :
    theta38 * E₂ (psi8 * theta38) * invOfUnit (F8^3) 1 =
      (psi8^2 * invOfUnit (F8^3) 1) * E₂ theta38 := by
  rw [map_mul]
  calc
    _ = (theta38 * E₂ psi8) * (invOfUnit (F8^3) 1 * E₂ theta38) := by ring
    _ = _ := by rw [show theta38 * E₂ psi8 = _ from hDup]; ring

theorem G_odd_eighth_eq12_iff_evenPart (hGauss : GaussMod32)
    (hDup : ThetaDuplicationMod8) {s : ℕ} (hs : Odd s) :
    coeff ((s^8+1)/2) (invOfUnit (full 1 12) 1) = 12 ↔
      coeff ((s^8-1)/16)
        (evenPart (psi8^2 * invOfUnit (F8^3) 1) * theta38) = 1 := by
  rw [G_odd_eighth_eq12_iff_mod8 hGauss hs, eighth_index_even hs,
    inner_product_duplication hDup]
  have h := congrArg (coeff ((s^8-1)/16))
    (evenPart_mul_expand (psi8^2 * invOfUnit (F8^3) 1) theta38)
  simpa only [evenPart, coeff_mk] using Iff.of_eq (congrArg (fun x : ZMod 8 => x = 1) h)

theorem G_odd_eighth_eq12_iff_cube (hGauss : GaussMod32)
    (hDup : ThetaDuplicationMod8) (hPsi : TriangularProductMod8) {s : ℕ} (hs : Odd s) :
    coeff ((s^8+1)/2) (invOfUnit (full 1 12) 1) = 12 ↔
      coeff ((s^8-1)/8) (F8^3 * E₂ theta38) = 1 := by
  rw [G_odd_eighth_eq12_iff_mod8 hGauss hs, inner_product_duplication hDup,
    psi_sq_mul_inv_cube hGauss hPsi]

end A000521InnerMod8


namespace A000521InnerMod8
open PowerSeries A000521Mod32Denominator

theorem G_odd_eighth_eq12_iff_even_cube (hGauss : GaussMod32)
    (hDup : ThetaDuplicationMod8) (hPsi : TriangularProductMod8) {s : ℕ} (hs : Odd s) :
    coeff ((s^8+1)/2) (invOfUnit (full 1 12) 1) = 12 ↔
      coeff ((s^8-1)/16) (evenPart (F8^3) * theta38) = 1 := by
  rw [G_odd_eighth_eq12_iff_evenPart hGauss hDup hs, psi_sq_mul_inv_cube hGauss hPsi]

/-- At every even triangular index, the signed Jacobi coefficient is one mod eight. -/
theorem signed_jacobi_weight_of_even_triangular (j : ℕ) (h : 2 ∣ j*(j+1)/2) :
    (-1 : ZMod 8)^j * (2*(j : ZMod 8)+1) = 1 := by
  have hp : j*(j+1) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have hj := Nat.mod_lt j (by decide : 0 < 2)
    interval_cases x : (j % 2) <;> decide
  have hh : j*(j+1)%4 = 0 := by
    obtain ⟨k,hk⟩ := h
    omega
  have hx : j % 4 = 0 ∨ j % 4 = 3 := by
    rw [Nat.mul_mod, Nat.add_mod j 1 4] at hh
    have hj := Nat.mod_lt j (by decide : 0 < 4)
    interval_cases x : (j % 4) <;> simp_all
  let a := j/4
  have hj : j = 4*a+j%4 := by dsimp [a]; omega
  conv_lhs => rw [hj]
  push_cast
  rw [pow_add, pow_mul]
  have h4 : (-1 : ZMod 8)^4 = 1 := by decide
  rw [h4, one_pow, one_mul]
  rcases hx with hx | hx <;> rw [hx] <;> push_cast <;>
    ring_nf <;> rw [show (8 : ZMod 8) = 0 by decide, mul_zero] <;> decide


/-- The triangular/square convolution equation is exactly a two-square equation. -/
theorem triangular_square_eighth_index {s : ℕ} (hs : Odd s) (j r : ℕ) :
    j*(j+1)/2 + 2*r^2 = (s^8-1)/8 ↔ (2*j+1)^2 + (4*r)^2 = s^8 := by
  have hh := Nat.odd_iff.mp hs
  have hn : s^8 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hf : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
    exact hf ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  rw [odd_square_index, show (4*r)^2 = 16*r^2 by ring]
  omega

end A000521InnerMod8


namespace A000521TwoSquareCount
open scoped ArithmeticFunction
open ArithmeticFunction Finset

private def chi : ArithmeticFunction (ZMod 8) :=
  ⟨fun n => (ZMod.χ₄ (n : ZMod 4) : ZMod 8), by decide⟩

private theorem chi_mult : IsMultiplicative chi := by
  constructor
  · decide
  · intro m n _
    change ((ZMod.χ₄ ((m*n : ℕ) : ZMod 4) : ℤ) : ZMod 8) =
      ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ZMod 8) * ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ZMod 8)
    simp only [Nat.cast_mul, map_mul, Int.cast_mul]

def divisorChar (n : ℕ) : ZMod 8 :=
  ∑ d ∈ n.divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ZMod 8)

private theorem divChar_conv (n : ℕ) :
    divisorChar n = ((↑(ArithmeticFunction.zeta) : ArithmeticFunction (ZMod 8)) * chi) n := by
  change (∑ d ∈ n.divisors, chi d) = _
  exact (coe_zeta_mul_apply (f := chi) (x := n)).symm

private theorem char_pow_sum (p a : ℕ) (hp : p.Prime) (ho : Odd p) :
    divisorChar (p^(8*a)) = 1 := by
  rw [divisorChar, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, map_pow, Int.cast_pow]
  have hh := Nat.odd_iff.mp ho
  have hh' : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hh' with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]
    simp [Nat.cast_add, Nat.cast_mul, show (8 : ZMod 8) = 0 by decide]
  · rw [ZMod.χ₄_nat_three_mod_four h]
    push_cast
    have H (k : ℕ) : ∑ j ∈ range (2*k+1), (-1 : ZMod 8)^j = 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ (-1 : ZMod 8) (2*k+1)]
        ring
    rw [show 8*a+1=2*(4*a)+1 by omega, H]

theorem eighth_divisorChar {s : ℕ} (hs : Odd s) : divisorChar (s^8) = 1 := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    have hpo : Odd p := by
      by_contra hn
      have hpe := Nat.not_odd_iff_even.mp hn
      have he := hpe.pow_of_ne_zero ha.ne'
      exact (Nat.not_even_iff_odd.mpr hs) he
    rw [←pow_mul, mul_comm a 8]
    exact char_pow_sum p a hp hpo
  | zero => simp at hs
  | one => decide
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp hs
    have hm := (isMultiplicative_zeta.natCast.mul chi_mult).map_mul_of_coprime (hab.pow 8 8)
    rw [mul_pow, divChar_conv, hm, ← divChar_conv, ← divChar_conv, iha hoa, ihb hob, mul_one]

end A000521TwoSquareCount


namespace A000521TwoSquareCount
open PowerSeries A000521Mod32Denominator A000521InnerMod8 Finset

def tri (j : ℕ) : ℕ := j*(j+1)/2

private theorem tri_inj : Function.Injective tri := by
  intro j u h
  have hh : (2*j+1)^2 = (2*u+1)^2 := by
    rw [odd_square_index, odd_square_index]
    exact congrArg (fun x : ℕ => 8*x+1) h
  simp only [pow_two] at hh
  have he := Nat.mul_self_inj.mp hh
  omega

private theorem le_tri (j : ℕ) : j ≤ tri j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · simp [h]
  · have hh := Nat.mul_le_mul_left j (show 2 ≤ j+1 by omega)
    simp only [tri]
    omega

noncomputable def signedTriangular8 : A000521InnerMod8.R8 := by
  classical
  exact PowerSeries.mk fun n =>
    if h : ∃ j, tri j = n then
      (-1 : ZMod 8)^(Nat.find h) * (2*(Nat.find h : ZMod 8)+1)
    else 0

def JacobiCubicMod8 : Prop := F8^3 = signedTriangular8

private theorem signed_coeff_tri (j : ℕ) :
    coeff (tri j) signedTriangular8 = (-1 : ZMod 8)^j * (2*(j : ZMod 8)+1) := by
  classical
  rw [signedTriangular8, coeff_mk, dif_pos (show ∃ u, tri u = tri j from ⟨j,rfl⟩)]
  have he : Nat.find (show ∃ u, tri u = tri j from ⟨j,rfl⟩) = j :=
    tri_inj (Nat.find_spec (show ∃ u, tri u = tri j from ⟨j,rfl⟩))
  rw [he]

private theorem signed_coeff_zero {n : ℕ} (h : ¬∃ j, tri j = n) :
    coeff n signedTriangular8 = 0 := by
  classical
  rw [signedTriangular8, coeff_mk, dif_neg h]

private def squareWeight (r : ℕ) : ℕ := if r = 0 then 1 else 2

private theorem theta_coeff_square (r : ℕ) :
    coeff (r^2) theta38 = (squareWeight r : ZMod 8) := by
  rw [theta38, coeff_map, theta3, coeff_mk, Nat.sqrt_eq']
  by_cases hr : r = 0
  · subst r
    simp [squareWeight]
  · simp [squareWeight, hr, show reduce8 (2 : ZMod 32) = 2 by decide]

private theorem theta_coeff_zero {n : ℕ} (h : ¬∃ r, r^2 = n) :
    coeff n theta38 = 0 := by
  rw [theta38, coeff_map, theta3, coeff_mk]
  have hn : n ≠ 0 := by
    rintro rfl
    exact h ⟨0, by decide⟩
  rw [if_neg hn, if_neg (fun e => h ⟨n.sqrt,e⟩), map_zero]

private def idxPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  (range (K+1) ×ˢ range (K+1)).filter fun p => tri p.1 + 2*p.2^2 = K

private theorem mem_idxPairs {K : ℕ} {p : ℕ × ℕ} :
    p ∈ idxPairs K ↔ tri p.1 + 2*p.2^2 = K := by
  have hr : p.2 ≤ p.2^2 := Nat.le_self_pow (by decide) _
  have hj := le_tri p.1
  simp [idxPairs, and_iff_right_iff_imp]
  omega

private noncomputable def supported (K : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal K).filter (fun p => ∃ j r, tri j = p.1 ∧ 2*r^2 = p.2)

private theorem theta_expand_even (r : ℕ) :
    coeff (2*r^2) (expand 2 (by decide) theta38) = (squareWeight r : ZMod 8) := by
  rw [coeff_expand_mul, theta_coeff_square]

private theorem theta_expand_zero {n : ℕ} (h : ¬∃ r, 2*r^2 = n) :
    coeff n (expand 2 (by decide) theta38) = 0 := by
  by_cases hd : 2 ∣ n
  · rw [coeff_expand, if_pos hd]
    apply theta_coeff_zero
    rintro ⟨r, hr⟩
    exact h ⟨r, by omega⟩
  · exact coeff_expand_of_not_dvd _ _ _ hd

private theorem weighted_coeff {K : ℕ} (hK : 2 ∣ K) :
    coeff K (signedTriangular8 * expand 2 (by decide) theta38) =
      ∑ p ∈ idxPairs K, (squareWeight p.2 : ZMod 8) := by
  classical
  rw [coeff_mul]
  have hsup : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
      coeff p.1 signedTriangular8 * coeff p.2 (expand 2 (by decide) theta38) =
    ∑ p ∈ supported K,
      coeff p.1 signedTriangular8 * coeff p.2 (expand 2 (by decide) theta38) := by
    symm
    rw [supported, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rfl
    · by_cases hj : ∃ j, tri j = p.1
      · obtain ⟨j,hj⟩ := hj
        have hr : ¬ ∃ r, 2*r^2 = p.2 := by
          rintro ⟨r,hr⟩
          exact hp ⟨j,r,hj,hr⟩
        rw [theta_expand_zero hr, mul_zero]
      · rw [signed_coeff_zero hj, zero_mul]
  rw [hsup]
  symm
  refine Finset.sum_bij (fun p _ => (tri p.1, 2*p.2^2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [supported, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨mem_idxPairs.mp hp, p.1,p.2,rfl,rfl⟩
  · intro p hp q hq h
    have h₁ := tri_inj (congrArg Prod.fst h)
    have h₂ : p.2^2 = q.2^2 := by
      have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    simp only [pow_two] at h₂
    exact Prod.ext h₁ (Nat.mul_self_inj.mp h₂)
  · intro p hp
    obtain ⟨he,j,r,hj,hr⟩ := Finset.mem_filter.mp hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    exact ⟨(j,r), mem_idxPairs.mpr (by simpa [hj,hr] using he), Prod.ext hj hr⟩
  · intro p hp
    have he := mem_idxPairs.mp hp
    have htr : 2 ∣ tri p.1 := by omega
    have hw := signed_jacobi_weight_of_even_triangular p.1 htr
    dsimp only
    rw [signed_coeff_tri, theta_expand_even, hw, one_mul]

end A000521TwoSquareCount

namespace A000521TwoSquareCount
open PowerSeries A000521Mod32Denominator A000521InnerMod8 Finset

private def signs (r : ℕ) : Finset Bool := if r = 0 then {false} else univ

private def bothSigns (K : ℕ) : Finset (Σ _ : ℕ × ℕ, Bool) :=
  (idxPairs K).sigma (fun p => signs p.2)

private def toCanonical (x : Σ _ : ℕ × ℕ, Bool) : ℕ × ℤ :=
  (2*x.1.1+1, if x.2 then -(x.1.2 : ℤ) else (x.1.2 : ℤ))

private theorem toCanonical_inj (K : ℕ) :
    Set.InjOn toCanonical (bothSigns K : Set (Σ _ : ℕ × ℕ, Bool)) := by
  rintro ⟨⟨j,r⟩,b⟩ ha ⟨⟨k,u⟩,c⟩ hb h
  have hj : j=k := by
    have hh := congrArg Prod.fst h
    change 2*j+1 = 2*k+1 at hh
    omega
  subst k
  have hr := congrArg Prod.snd h
  change (if b then -(r : ℤ) else (r : ℤ)) = (if c then -(u : ℤ) else (u : ℤ)) at hr
  have ha' : b ∈ signs r := (mem_sigma.mp ha).2
  have hb' : c ∈ signs u := (mem_sigma.mp hb).2
  cases b <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true] at hr
  · have hh : r=u := by omega
    subst u
    rfl
  · have hu : u=0 := by omega
    simp [hu, signs] at hb'
  · have hu : r=0 := by omega
    simp [hu, signs] at ha'
  · have hh : r=u := by omega
    subst u
    rfl

/-- Canonical two-square representations: the positive odd coordinate is first,
    and the signed second coordinate is stored after dividing it by four. -/
def oddFourRepSet (s : ℕ) : Finset (ℕ × ℤ) :=
  (bothSigns ((s^8-1)/8)).image toCanonical

theorem mem_oddFourRepSet {s v : ℕ} {r : ℤ} (hs : Odd s) :
    (v,r) ∈ oddFourRepSet s ↔ Odd v ∧ (v : ℤ)^2 + (4*r)^2 = (s : ℤ)^8 := by
  constructor
  · intro hm
    obtain ⟨⟨⟨j,u⟩,b⟩, hx, hp⟩ := mem_image.mp hm
    have hj := (mem_sigma.mp hx).1
    have he := (triangular_square_eighth_index hs j u).mp (mem_idxPairs.mp hj)
    have hv := congrArg Prod.fst hp
    have hr := congrArg Prod.snd hp
    change 2*j+1 = v at hv
    change (if b then -(u : ℤ) else (u : ℤ)) = r at hr
    rw [← hv, ← hr]
    change Odd (2*j+1) ∧ ((2*j+1 : ℕ) : ℤ)^2 +
      (4 * (if b then -(u : ℤ) else (u : ℤ)))^2 = (s : ℤ)^8
    refine ⟨⟨j,rfl⟩,?_⟩
    have he' : ((2*j+1 : ℕ) : ℤ)^2 + (4*(u : ℤ))^2 = (s : ℤ)^8 := by exact_mod_cast he
    cases b
    · exact he'
    · change ((2*j+1 : ℕ) : ℤ)^2 + (4 * -(u : ℤ))^2 = (s : ℤ)^8
      rw [mul_neg, neg_sq]
      exact he'
  · rintro ⟨⟨j,hj⟩, he⟩
    subst v
    let u := r.natAbs
    have hr : r = (u : ℤ) ∨ r = -(u : ℤ) := by
      exact Int.natAbs_eq r
    have he' : (2*j+1)^2 + (4*u)^2 = s^8 := by
      have hh : ((2*j+1 : ℕ) : ℤ)^2 + (4*(u : ℤ))^2 = (s : ℤ)^8 := by
        rcases hr with hr | hr
        · rwa [hr] at he
        · simpa only [hr, mul_neg, neg_sq] using he
      exact_mod_cast hh
    have hidx : (j,u) ∈ idxPairs ((s^8-1)/8) :=
      mem_idxPairs.mpr ((triangular_square_eighth_index hs j u).mpr he')
    by_cases hr0 : r = (u : ℤ)
    · apply mem_image.mpr
      refine ⟨⟨(j,u),false⟩, mem_sigma.mpr ⟨hidx, ?_⟩, ?_⟩
      · by_cases hu : u=0 <;> simp [signs,hu]
      · simp [toCanonical, hr0, Nat.mul_comm]
    · have hneg := hr.resolve_left hr0
      have hu : u ≠ 0 := by
        intro hh
        apply hr0
        simp [hh] at hneg ⊢
        exact hneg
      apply mem_image.mpr
      refine ⟨⟨(j,u),true⟩, mem_sigma.mpr ⟨hidx, ?_⟩, ?_⟩
      · simp [signs,hu]
      · simp [toCanonical, hneg, Nat.mul_comm]

private theorem count_canonical (s : ℕ) :
    (oddFourRepSet s).card = ∑ p ∈ idxPairs ((s^8-1)/8), squareWeight p.2 := by
  rw [oddFourRepSet, card_image_of_injOn (toCanonical_inj _), bothSigns, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.2=0 <;> simp [signs, squareWeight, hp]

/-- The precise, normalized modulo-eight instance of Jacobi's two-square count.
    This is an explicit hypothesis, not a consequence of Mathlib's existence theorem. -/
def JacobiTwoSquaresMod8 (s : ℕ) : Prop :=
  ((oddFourRepSet s).card : ZMod 8) = divisorChar (s^8)

theorem coeff_even_cube_eq_canonical_count (hCubic : JacobiCubicMod8)
    {s : ℕ} (hs : Odd s) :
    coeff ((s^8-1)/16) (evenPart (F8^3) * theta38) = ((oddFourRepSet s).card : ZMod 8) := by
  have he := congrArg (coeff ((s^8-1)/16)) (evenPart_mul_expand (F8^3) theta38)
  simp only [evenPart, coeff_mk] at he
  change coeff (2*((s^8-1)/16)) _ = coeff ((s^8-1)/16) (evenPart (F8^3)*theta38) at he
  rw [← he, ← eighth_index_even hs, show F8^3 = _ from hCubic,
    weighted_coeff (show 2 ∣ (s^8-1)/8 from ⟨_, eighth_index_even hs⟩), count_canonical]
  push_cast
  rfl

theorem coeff_even_cube_eq_one (hCubic : JacobiCubicMod8)
    {s : ℕ} (hs : Odd s) (hTwo : JacobiTwoSquaresMod8 s) :
    coeff ((s^8-1)/16) (evenPart (F8^3) * theta38) = 1 := by
  rw [coeff_even_cube_eq_canonical_count hCubic hs, show _ = divisorChar (s^8) from hTwo,
    eighth_divisorChar hs]

theorem G_odd_eighth_eq12_of_jacobi (hGauss : GaussMod32)
    (hDup : ThetaDuplicationMod8) (hPsi : TriangularProductMod8)
    (hCubic : JacobiCubicMod8) {s : ℕ} (hs : Odd s) (hTwo : JacobiTwoSquaresMod8 s) :
    coeff ((s^8+1)/2) (invOfUnit (full 1 12) 1) = 12 :=
  (G_odd_eighth_eq12_iff_even_cube hGauss hDup hPsi hs).mpr
    (coeff_even_cube_eq_one hCubic hs hTwo)

end A000521TwoSquareCount


namespace A000521TwoSquareCount
open Finset PowerSeries A000521Mod32Denominator A000521InnerMod8

private theorem mod16_split {x y : ℤ} (h : (x^2+y^2)%16=1) :
    (x%2=1 ∧ y%4=0) ∨ (y%2=1 ∧ x%4=0) := by
  let a : Fin 16 := ⟨(x % 16).toNat, by omega⟩
  let b : Fin 16 := ⟨(y % 16).toNat, by omega⟩
  have ha : (a.val : ℤ) = x % 16 := by dsimp [a]; omega
  have hb : (b.val : ℤ) = y % 16 := by dsimp [b]; omega
  have ht : ∀ a b : Fin 16, (((a.val : ℤ)^2+(b.val : ℤ)^2)%16=1) →
      ((a.val : ℤ)%2=1 ∧ (b.val : ℤ)%4=0) ∨
      ((b.val : ℤ)%2=1 ∧ (a.val : ℤ)%4=0) := by decide
  have he : (((a.val : ℤ)^2+(b.val : ℤ)^2)%16=1) := by
    simp only [pow_two, ha, hb]
    rw [Int.add_emod, ← Int.mul_emod x x 16, ← Int.mul_emod y y 16, ← Int.add_emod]
    simpa only [pow_two] using h
  have hh := ht a b he
  rw [ha,hb] at hh
  omega

private def putSign (b : Bool) (x : ℤ) : ℤ := if b then -x else x

private theorem putSign_odd {v : ℕ} (h : Odd v) (b : Bool) :
    putSign b (v : ℤ) % 2 = 1 := by
  have h' := Nat.odd_iff.mp h
  cases b <;> simp [putSign] <;> omega

private theorem putSign_inj {v w : ℕ} (hv : 0 < v) (_hw : 0 < w)
    {b c : Bool} (h : putSign b (v : ℤ) = putSign c (w : ℤ)) : v=w ∧ b=c := by
  cases b <;> cases c <;> simp [putSign] at h ⊢ <;> omega

private def orient (p : (ℕ × ℤ) × (Bool × Bool)) : ℤ × ℤ :=
  if p.2.2 then (4*p.1.2, putSign p.2.1 (p.1.1 : ℤ))
  else (putSign p.2.1 (p.1.1 : ℤ), 4*p.1.2)

/-- The ordinary signed and ordered representations of s^8 as a sum of two squares. -/
def twoSquareRepSet (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.product (oddFourRepSet s) (univ : Finset (Bool × Bool))).image orient

private theorem orient_inj {s : ℕ} (hs : Odd s) :
    Set.InjOn orient (↑(Finset.product (oddFourRepSet s) (univ : Finset (Bool × Bool))) : Set _) := by
  rintro ⟨⟨v,r⟩,b,d⟩ hp ⟨⟨w,u⟩,c,e⟩ hq h
  have hv := ((mem_oddFourRepSet hs).mp (mem_product.mp hp).1).1
  have hw := ((mem_oddFourRepSet hs).mp (mem_product.mp hq).1).1
  have hvpos := Nat.odd_iff.mp hv
  have hwpos := Nat.odd_iff.mp hw
  have hvo := putSign_odd hv b
  have hwo := putSign_odd hw c
  cases d <;> cases e
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change putSign b (v : ℤ) = putSign c (w : ℤ) at h₁
    change 4*r = 4*u at h₂
    obtain ⟨rfl,rfl⟩ := putSign_inj (by omega) (by omega) h₁
    have hu : r=u := by omega
    subst u
    rfl
  · have hh := congrArg Prod.fst h
    change putSign b (v : ℤ) = 4*u at hh
    omega
  · have hh := congrArg Prod.fst h
    change 4*r = putSign c (w : ℤ) at hh
    omega
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change 4*r = 4*u at h₁
    change putSign b (v : ℤ) = putSign c (w : ℤ) at h₂
    obtain ⟨rfl,rfl⟩ := putSign_inj (by omega) (by omega) h₂
    have hu : r=u := by omega
    subst u
    rfl

theorem two_square_card_four_mul {s : ℕ} (hs : Odd s) :
    (twoSquareRepSet s).card = 4 * (oddFourRepSet s).card := by
  rw [twoSquareRepSet, card_image_of_injOn (orient_inj hs)]
  change ((oddFourRepSet s) ×ˢ (univ : Finset (Bool×Bool))).card = _
  rw [card_product]
  have h : (univ : Finset (Bool×Bool)).card = 4 := by decide
  rw [h, Nat.mul_comm]

private theorem canonicalize {s : ℕ} (hs : Odd s) {x y : ℤ}
    (hx : x%2=1) (hy : y%4=0) (h : x^2+y^2=(s:ℤ)^8) :
    ∃ (v : ℕ) (r : ℤ) (b : Bool),
      (v,r) ∈ oddFourRepSet s ∧ putSign b (v : ℤ) = x ∧ 4*r=y := by
  let v := x.natAbs
  let r := y/4
  have hy' : 4*r=y := by dsimp [r]; omega
  have hx' : x = (v : ℤ) ∨ x = -(v : ℤ) := Int.natAbs_eq x
  rcases hx' with hpos | hneg
  · refine ⟨v,r,false,(mem_oddFourRepSet hs).mpr ⟨Nat.odd_iff.mpr (by omega),?_⟩,hpos.symm,hy'⟩
    rwa [hy', ← hpos]
  · refine ⟨v,r,true,(mem_oddFourRepSet hs).mpr ⟨Nat.odd_iff.mpr (by omega),?_⟩,hneg.symm,hy'⟩
    rw [hy']
    simpa only [hneg, neg_sq] using h

theorem mem_twoSquareRepSet {s : ℕ} (hs : Odd s) {x y : ℤ} :
    (x,y) ∈ twoSquareRepSet s ↔ x^2+y^2=(s:ℤ)^8 := by
  constructor
  · intro hm
    obtain ⟨⟨⟨v,r⟩,b,d⟩,hp,he⟩ := mem_image.mp hm
    have hh := ((mem_oddFourRepSet hs).mp (mem_product.mp hp).1).2
    have hb : (putSign b (v : ℤ))^2 = (v : ℤ)^2 := by
      cases b
      · rfl
      · exact neg_sq (v : ℤ)
    rcases d with d | d
    · change (putSign b (v : ℤ), 4*r) = (x,y) at he
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2, hb]
      exact hh
    · change (4*r, putSign b (v : ℤ)) = (x,y) at he
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2, hb, add_comm]
      exact hh
  · intro h
    have hn : s^8%16=1 := by
      have hh := Nat.odd_iff.mp hs
      rw [Nat.pow_mod]
      have hf : ∀ x : Fin 16, x.val % 2 = 1 → x.val ^ 8 % 16 = 1 := by decide
      exact hf ⟨s % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    have hni : (s : ℤ)^8%16=1 := by exact_mod_cast hn
    obtain hxy | hyx := mod16_split (h ▸ hni)
    · obtain ⟨v,r,b,hv,hx,hy⟩ := canonicalize hs hxy.1 hxy.2 h
      exact mem_image.mpr ⟨((v,r),(b,false)), mem_product.mpr ⟨hv,mem_univ _⟩, Prod.ext hx hy⟩
    · obtain ⟨v,r,b,hv,hy,hx⟩ := canonicalize hs hyx.1 hyx.2 (by simpa only [add_comm] using h)
      exact mem_image.mpr ⟨((v,r),(b,true)), mem_product.mpr ⟨hv,mem_univ _⟩, Prod.ext hx hy⟩

/-- The classical integer-valued Jacobi formula, specialized to s^8. -/
def JacobiTwoSquaresFormula (s : ℕ) : Prop :=
  ((twoSquareRepSet s).card : ℤ) =
     4 * ∑ d ∈ (s^8).divisors, ZMod.χ₄ (d : ZMod 4)

theorem normalized_of_jacobi_formula {s : ℕ} (hs : Odd s)
    (h : JacobiTwoSquaresFormula s) : JacobiTwoSquaresMod8 s := by
  unfold JacobiTwoSquaresFormula at h
  rw [two_square_card_four_mul hs] at h
  push_cast at h
  have he : ((oddFourRepSet s).card : ℤ) =
      ∑ d ∈ (s^8).divisors, ZMod.χ₄ (d : ZMod 4) := by omega
  unfold JacobiTwoSquaresMod8 divisorChar
  exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 8)) he

theorem G_odd_eighth_eq12_of_two_square_formula (hGauss : GaussMod32)
    (hDup : ThetaDuplicationMod8) (hPsi : TriangularProductMod8)
    (hCubic : JacobiCubicMod8) {s : ℕ} (hs : Odd s) (hTwo : JacobiTwoSquaresFormula s) :
    coeff ((s^8+1)/2) (invOfUnit (full 1 12) 1) = 12 :=
  G_odd_eighth_eq12_of_jacobi hGauss hDup hPsi hCubic hs (normalized_of_jacobi_formula hs hTwo)

end A000521TwoSquareCount


namespace A000521TwoSquaresComplete
open Finset A000521GaussianIntPrimePowers A000521TwoSquareCount

theorem normRepSet_card_eighth {s : ℕ} (hs : Odd s) :
    (normRepSet (s^8)).card = (twoSquareRepSet s).card := by
  classical
  apply card_bij (fun z _ => (z.re,z.im))
  · intro z hz
    have hn := mem_normRepSet.mp hz
    rw [norm_eq_sq_add_sq,Nat.cast_pow] at hn
    exact (mem_twoSquareRepSet hs).mpr hn
  · intro x _ y _ h
    exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ h
    refine ⟨⟨x,y⟩,mem_normRepSet.mpr ?_,rfl⟩
    rw [norm_eq_sq_add_sq,Nat.cast_pow]
    exact (mem_twoSquareRepSet hs).mp h

theorem jacobiTwoSquaresFormula {s : ℕ} (hs : Odd s) : JacobiTwoSquaresFormula s := by
  change ((twoSquareRepSet s).card : ℤ) = 4*chi4SumInt (s^8)
  rw [← normRepSet_card_eighth hs]
  exact normRepSet_card_odd hs.pow

end A000521TwoSquaresComplete

namespace A000521NormHalving

open GaussianInt Finset

open A000521GaussianIntPrimePowers

/-- The Gaussian integer `1 + i` of norm `2`. -/
private def onePlusI : GaussianInt := ⟨1, 1⟩

private theorem norm_onePlusI : onePlusI.norm = 2 := by decide

private theorem onePlusI_ne_zero : onePlusI ≠ 0 := by decide

/-- Multiplication by `1 + i` maps `normRepSet m` bijectively onto `normRepSet (2 * m)`. -/
theorem normRepSet_card_two_mul (m : ℕ) :
    (normRepSet (2 * m)).card = (normRepSet m).card := by
  symm
  apply Finset.card_bij (fun w _ => onePlusI * w)
  · intro w hw
    rw [mem_normRepSet] at hw ⊢
    rw [Zsqrtd.norm_mul, norm_onePlusI, hw]
    push_cast
    ring
  · intro w₁ _ w₂ _ heq
    exact mul_left_cancel₀ onePlusI_ne_zero heq
  · intro z hz
    rw [mem_normRepSet] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 2 * (m : ℤ) := by
      have h1 := (norm_eq_sq_add_sq z).symm.trans hz
      push_cast at h1
      exact h1
    -- Since `z.re^2 + z.im^2` is even, `z.re` and `z.im` have the same parity:
    have hpar : (z.re + z.im) % 2 = 0 ∧ (z.im - z.re) % 2 = 0 := by
      have hmod2 : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by omega
      have hre2 : z.re ^ 2 % 2 = z.re % 2 := by
        rw [pow_two, Int.mul_emod]
        have h := Int.emod_nonneg z.re (by decide : (2 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 2)
        interval_cases (z.re % 2) <;> decide
      have him2 : z.im ^ 2 % 2 = z.im % 2 := by
        rw [pow_two, Int.mul_emod]
        have h := Int.emod_nonneg z.im (by decide : (2 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos z.im (by decide : (0 : ℤ) < 2)
        interval_cases (z.im % 2) <;> decide
      omega
    let w : GaussianInt := ⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩
    have hmul : onePlusI * w = z := by
      ext
      · simp only [onePlusI, w, Zsqrtd.re_mul]
        omega
      · simp only [onePlusI, w, Zsqrtd.im_mul]
        omega
    refine ⟨w, mem_normRepSet.mpr ?_, hmul⟩
    have hnorm_eq : (2 : ℤ) * w.norm = (2 : ℤ) * (m : ℤ) := by
      calc
        (2 : ℤ) * w.norm = onePlusI.norm * w.norm := by rw [norm_onePlusI]
        _ = (onePlusI * w).norm := (Zsqrtd.norm_mul _ _).symm
        _ = z.norm := by rw [hmul]
        _ = ((2 * m : ℕ) : ℤ) := hz
        _ = (2 : ℤ) * (m : ℤ) := by push_cast; ring
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hnorm_eq

/-- Iterated halving: for any `e : ℕ` and `u : ℕ`, `r₂(2^e * u) = r₂(u)`. -/
theorem normRepSet_card_two_pow_mul (e u : ℕ) :
    (normRepSet (2 ^ e * u)).card = (normRepSet u).card := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, normRepSet_card_two_mul, ih]

/-- Every positive `m : ℕ` decomposes as `m = 2 ^ e * u` with `Odd u`,
    and `(normRepSet (2 * m)).card = (normRepSet u).card`. -/
theorem normRepSet_card_two_mul_eq_odd_part {m : ℕ} (hm : 0 < m) :
    ∃ (e u : ℕ), m = 2 ^ e * u ∧ Odd u ∧
      (normRepSet (2 * m)).card = (normRepSet u).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hev : Even m
    · obtain ⟨k, rfl⟩ := hev
      have hk_pos : 0 < k := by omega
      obtain ⟨e, u, hk_eq, hu_odd, hcard⟩ := ih k (by omega) hk_pos
      refine ⟨e + 1, u, ?_, hu_odd, ?_⟩
      · rw [pow_succ', mul_assoc, ← hk_eq]; ring
      · rw [normRepSet_card_two_mul, ← two_mul, hcard]
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hev
      refine ⟨0, m, by simp, hm_odd, normRepSet_card_two_mul m⟩

/-- The two-square count at a positive even norm, reduced to its odd part. -/
theorem normRepSet_card_two_mul_eq_chi4_odd_part {m : ℕ} (hm : 0 < m) :
    ∃ (e u : ℕ), m = 2 ^ e * u ∧ Odd u ∧
      ((normRepSet (2 * m)).card : ℤ) = 4 * chi4SumInt u := by
  obtain ⟨e, u, he, hu, hcard⟩ := normRepSet_card_two_mul_eq_odd_part hm
  exact ⟨e, u, he, hu, by rw [hcard, A000521TwoSquaresComplete.normRepSet_card_odd hu]⟩

end A000521NormHalving



namespace A000521Mod32LogDerivative
open PowerSeries

abbrev R32 := PowerSeries (ZMod 32)
noncomputable def E (P : R32) : R32 := X * derivative (ZMod 32) P

theorem coeff_E (P : R32) (n : ℕ) :
    coeff n (E P) = (n : ZMod 32) * coeff n P := by
  cases n with
  | zero => simp [E]
  | succ n =>
    unfold E
    rw [← pow_one (X : R32), coeff_X_pow_mul', if_pos (by omega),
      show n + 1 - 1 = n by omega, coeff_derivative]
    push_cast
    ring

private theorem E_mul (P Q : R32) : E (P * Q) = E P * Q + P * E Q := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

private theorem E_one : E (1 : R32) = 0 := by simp [E]

private theorem E_sub (P Q : R32) : E (P - Q) = E P - E Q := by
  simp [E, mul_sub]

private theorem E_pow (P : R32) (k : ℕ) : E (P ^ k) = (k : R32) * P ^ (k - 1) * E P := by
  rw [E, derivative_pow, E]
  ring

private theorem E_X_pow (k : ℕ) : E ((X : R32) ^ k) = C (k : ZMod 32) * X ^ k := by
  ext n
  rw [coeff_E, coeff_C_mul, coeff_X_pow]
  split <;> simp_all

noncomputable def geo : R32 := PowerSeries.mk fun _ => 1

private theorem geo_mul : geo * (1 - (X : R32)) = 1 := by
  ext n
  unfold geo
  rw [mul_sub, mul_one, map_sub, coeff_mk, ← pow_one (X : R32), coeff_mul_X_pow', coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, show 1 ≤ n by omega]

noncomputable def lambert (k : ℕ) (hk : k ≠ 0) : R32 :=
  C (k : ZMod 32) * X ^ k * expand k hk geo

private theorem lambert_mul (k : ℕ) (hk : k ≠ 0) :
    lambert k hk * (1 - (X : R32) ^ k) = C (k : ZMod 32) * X ^ k := by
  have hh := congrArg (expand k hk (R := ZMod 32)) geo_mul
  rw [map_mul, map_sub, map_one, expand_X] at hh
  rw [lambert, mul_assoc, hh, mul_one]

private theorem coeff_lambert (k n : ℕ) (hk : k ≠ 0) :
    coeff n (lambert k hk) = if k ≤ n ∧ k ∣ n then (k : ZMod 32) else 0 := by
  rw [lambert, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [if_pos h, coeff_expand, geo, coeff_mk]
    have he : k ∣ n - k ↔ k ∣ n := by
      have ha : n - k + k = n := Nat.sub_add_cancel h
      have hb : k ∣ n - k ↔ k ∣ n - k + k := Nat.dvd_add_iff_left (dvd_refl k)
      rwa [ha] at hb
    by_cases hd : k ∣ n <;> simp [h, hd, he]
  · simp [h]

noncomputable def Apart (N : ℕ) : R32 := ∑ k ∈ Finset.range N, lambert (k + 1) (by omega)

noncomputable def A : R32 :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 n : ZMod 32)

private theorem coeff_Apart (n N : ℕ) (hn : n ≤ N) : coeff n (Apart N) = coeff n A := by
  classical
  rw [Apart, map_sum, A, coeff_mk, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp only [coeff_lambert, pow_one]
  let f : ℕ → ZMod 32 := fun k => if k ≤ n ∧ k ∣ n then (k : ZMod 32) else 0
  change (∑ k ∈ Finset.range N, f (k+1)) = ∑ d ∈ n.divisors, (d : ZMod 32)
  have f0 : f 0 = 0 := by simp [f]
  rw [← add_zero (∑ k ∈ Finset.range N, f (k+1)), ← f0, ← Finset.sum_range_succ']
  symm
  calc
    (∑ d ∈ n.divisors, (d : ZMod 32)) = ∑ d ∈ n.divisors, f d := by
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

open A000521Mod32Denominator in
private theorem E_trunc (N : ℕ) :
    E (trunc 1 1 N) = - Apart N * trunc 1 1 N := by
  induction N with
  | zero => simp [A000521Mod32Denominator.trunc, Apart, E_one]
  | succ N ih =>
    have ht : trunc 1 1 (N+1) = trunc 1 1 N * (1 - (X : R32) ^ (N+1)) := by
      simp [A000521Mod32Denominator.trunc, Finset.prod_range_succ]
    have hA : Apart (N+1) = Apart N + lambert (N+1) (by omega) := by
      simp [Apart, Finset.sum_range_succ]
    rw [ht, hA, E_mul, ih, E_sub, E_one, E_X_pow, zero_sub]
    linear_combination trunc 1 1 N * lambert_mul (N+1) (by omega)

open A000521Mod32Denominator in
theorem E_F : E (full 1 1) = - A * full 1 1 := by
  ext n
  have hh := congrArg (coeff n) (E_trunc n)
  rw [coeff_E, coeff_trunc_eq_full 1 1 n n (by decide) le_rfl] at hh
  rw [coeff_E, hh]
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [map_neg, map_neg, coeff_Apart p.1 n (by omega),
    coeff_trunc_eq_full 1 1 n p.2 (by decide) (by omega)]

open A000521Mod32Denominator in
noncomputable def G : R32 := invOfUnit (full 1 12) 1

open A000521Mod32Denominator in
theorem E_G : E G = 12 * A * G := by
  have hD : E (full 1 12) = -12 * A * full 1 12 := by
    rw [← full_pow 12, E_pow, E_F]
    rw [show (full 1 1 : R32) ^ 12 = (full 1 1) ^ (12 - 1) * full 1 1 by rw [← pow_succ]]
    push_cast
    ring
  have hG : (full 1 12 : R32) * G = 1 :=
    mul_invOfUnit _ _ (by simpa using full_const 1 12)
  have hh := congrArg E hG
  rw [E_mul, hD, E_one] at hh
  have hh' : (full 1 12 : R32) * E G = 12 * A := by
    calc
      _ = 12 * A * (full 1 12 * G) := by linear_combination hh
      _ = _ := by rw [hG, mul_one]
  calc
    E G = G * (full 1 12 * E G) := by rw [← mul_assoc, mul_comm G, hG, one_mul]
    _ = _ := by rw [hh']; ring

end A000521Mod32LogDerivative


/-! Odd-degree coefficient divisibility for the Euler series F^(-12). -/
namespace A000521F12Mod4
open PowerSeries

section Euler
variable {R : Type*} [CommRing R]
noncomputable def trunc (d e N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range N, (1 - X ^ ((k + 1) * d) : PowerSeries R) ^ e

private theorem factor_sub_one (x : PowerSeries R) (e : ℕ) :
    ∃ U : PowerSeries R, (1 - x) ^ e = 1 + x * U := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U - 1 - x * U, ?_⟩
    rw [pow_succ, hU]
    ring

private theorem trunc_step (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc (R := R) d e (N + 1)) = coeff n (trunc d e N) := by
  obtain ⟨U, hU⟩ := factor_sub_one ((X : PowerSeries R) ^ ((N + 1) * d)) e
  have hlt : n < (N + 1) * d := by
    calc
      n < N + 1 := by omega
      _ = (N + 1) * 1 := by simp
      _ ≤ (N + 1) * d := Nat.mul_le_mul_left _ (by omega)
  simp only [trunc, Finset.prod_range_succ, hU, mul_add, mul_one, map_add]
  rw [mul_left_comm, coeff_X_pow_mul', if_neg (by omega), add_zero]

noncomputable def full (d e : ℕ) : PowerSeries R := PowerSeries.mk fun n => coeff n (trunc d e n)

private theorem coeff_trunc_eq_full (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc (R := R) d e N) = coeff n (full d e) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  clear hn
  induction k with
  | zero => simp [full]
  | succ k ih => rw [Nat.add_succ, trunc_step d e _ n hd (by omega), ih]

private theorem full_const (d e : ℕ) : constantCoeff (full (R := R) d e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, full, coeff_mk, trunc, Finset.prod_range_zero]
  simp

private theorem trunc_expand_two (e N : ℕ) :
    trunc (R := R) 2 e N = expand 2 (by decide) (trunc 1 e N) := by
  unfold trunc
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp [map_pow, map_sub, ← pow_mul, Nat.mul_comm]

theorem full_expand_two (e : ℕ) : full (R := R) 2 e = expand 2 (by decide) (full 1 e) := by
  ext n
  rw [← coeff_trunc_eq_full 2 e n n (by decide) le_rfl, trunc_expand_two, coeff_expand, coeff_expand]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, if_pos hn, coeff_trunc_eq_full 1 e n (n / 2) (by decide) (by omega)]
  · simp [hn]

theorem inv_full_expand_two (e : ℕ) :
    invOfUnit (full (R := R) 2 e) 1 = expand 2 (by decide) (invOfUnit (full 1 e) 1) := by
  let f := expand 2 (by decide) (R := R)
  change invOfUnit (full 2 e) 1 = f (invOfUnit (full 1 e) 1)
  have hL : invOfUnit (full (R := R) 2 e) 1 * full 2 e = 1 :=
    invOfUnit_mul _ _ (by simpa using full_const (R := R) 2 e)
  have hR : full 2 e * f (invOfUnit (full 1 e) 1) = 1 := by
    rw [full_expand_two, ← map_mul, mul_invOfUnit, map_one]
    simpa using full_const (R := R) 1 e
  calc
    _ = invOfUnit (full 2 e) 1 * (full 2 e * f (invOfUnit (full 1 e) 1)) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]


end Euler

private abbrev R4 := PowerSeries (ZMod 4)
private abbrev R32 := PowerSeries (ZMod 32)

theorem one_sub_pow_four_mod4 (x : R4) : (1 - x) ^ 4 = (1 - x ^ 2) ^ 2 := by
  have h4 : (4 : R4) = 0 := by
    change C (4 : ZMod 4) = 0
    rw [show (4 : ZMod 4) = 0 by decide, map_zero]
  calc
    (1 - x) ^ 4 = (1 - x ^ 2) ^ 2 - 4 * x * (1 - x) ^ 2 := by ring
    _ = _ := by rw [h4, zero_mul, zero_mul, sub_zero]

def reduce4 : ZMod 32 →+* ZMod 4 := ZMod.castHom (by decide) _

noncomputable def G : R32 := invOfUnit (full 1 12) 1

theorem denom_map_mod4 : PowerSeries.map reduce4 (full 1 12 : R32) = full 2 6 := by
  ext n
  simp only [full, coeff_mk, coeff_map]
  rw [← coeff_map]
  unfold trunc
  rw [map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [map_pow, map_sub, map_one, map_X, mul_one]
  rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, one_sub_pow_four_mod4, ← pow_mul, ← pow_mul]

theorem G_map_mod4 :
    PowerSeries.map reduce4 G = expand 2 (by decide) (invOfUnit (full 1 6) 1) := by
  rw [← inv_full_expand_two]
  let f := PowerSeries.map reduce4
  have hD : (full 1 12 : R32) * G = 1 :=
    mul_invOfUnit _ 1 (by simpa using full_const (R := ZMod 32) 1 12)
  have hL : f G * full 2 6 = 1 := by
    have hh := congrArg f hD
    change f (full 1 12 * G) = f 1 at hh
    rw [map_mul, map_one, denom_map_mod4] at hh
    rwa [mul_comm] at hh
  have hR : (full 2 6 : R4) * invOfUnit (full 2 6) 1 = 1 :=
    mul_invOfUnit _ 1 (by simpa using full_const (R := ZMod 4) 2 6)
  change f G = _
  calc
    _ = f G * (full 2 6 * invOfUnit (full 2 6) 1) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]

theorem G_coeff_odd_mod4_zero {m : ℕ} (hm : Odd m) : reduce4 (coeff m G) = 0 := by
  rw [← coeff_map, G_map_mod4]
  exact coeff_expand_of_not_dvd _ _ _ (by have h := Nat.odd_iff.mp hm; omega)

theorem G_coeff_divisible_by_four_of_odd {m : ℕ} (hm : Odd m) :
    4 ∣ (coeff m G).val := by
  have h := G_coeff_odd_mod4_zero hm
  have hh : ((coeff m G).val : ZMod 4) = 0 := by
    simpa [reduce4] using h
  have hh' := congrArg ZMod.val hh
  rw [ZMod.val_natCast] at hh'
  exact Nat.dvd_of_mod_eq_zero hh'

theorem G_coeff_two_mod4 : reduce4 (coeff 2 G) = 2 := by
  rw [← coeff_map, G_map_mod4]
  change coeff (2*1) (expand 2 (by decide) (invOfUnit (full 1 6 : R4) 1)) = 2
  rw [coeff_expand_mul]
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hA : coeff 1 (full 1 6 : R4) = 2 := by
    rw [full, coeff_mk, trunc, Finset.prod_range_one, mul_one, pow_one, coeff_one_pow]
    norm_num [coeff_one, coeff_one_X]
    decide
  rw [coeff_invOfUnit, if_neg (by decide), h1]
  simp [hA, coeff_zero_eq_constantCoeff]
  decide

end A000521F12Mod4


namespace A000521Mod32LogDerivative
open PowerSeries A000521Mod32Denominator

def FourSquaresMod32 : Prop :=
  evenPart (theta4 ^ 4) = 1 + 24 * (A - 2 * expand 2 (by decide) A)

private theorem odd_coeff_killed {m : ℕ} (hm : Odd m) :
    coeff m (48 * (expand 2 (by decide) A * G)) = 0 := by
  let f := A000521F12Mod4.reduce4
  have hG : PowerSeries.map f G = expand 2 (by decide)
      (invOfUnit (A000521F12Mod4.full 1 6) 1) := A000521F12Mod4.G_map_mod4
  have hh : f (coeff m (expand 2 (by decide) A * G)) = 0 := by
    rw [← coeff_map, map_mul, map_expand, hG, ← map_mul]
    exact coeff_expand_of_not_dvd _ _ _ (by have h := Nat.odd_iff.mp hm; omega)
  change coeff m (C (48 : ZMod 32) * (expand 2 (by decide) A * G)) = 0
  rw [coeff_C_mul]
  exact (by decide : ∀ x : ZMod 32, A000521F12Mod4.reduce4 x = 0 → 48 * x = 0) _ hh

theorem theta_main_coeff_odd (hFour : FourSquaresMod32) {m : ℕ} (hm : Odd m) :
    coeff m (evenPart (theta4 ^ 4) * G) = (2 * (m : ZMod 32) + 1) * coeff m G := by
  rw [show evenPart (theta4 ^ 4) = _ from hFour]
  have h : (1 + 24 * (A - 2 * expand 2 (by decide) A)) * G =
      G + 2 * E G - 48 * (expand 2 (by decide) A * G) := by
    rw [E_G]
    ring
  rw [h, map_sub, map_add, odd_coeff_killed hm, sub_zero]
  change coeff m G + coeff m (C (2 : ZMod 32) * E G) = _
  rw [coeff_C_mul, coeff_E]
  ring

theorem inv_denom_main_coeff_odd (hGauss : GaussMod32)
    (hFour : FourSquaresMod32) {m : ℕ} (hm : Odd m) :
    coeff (2 * m) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) =
      (2 * (m : ZMod 32) + 1) * coeff m G := by
  rw [inv_denom_even_coeff_theta4 hGauss]
  exact theta_main_coeff_odd hFour hm

end A000521Mod32LogDerivative

/-!
# OEIS A000521: formal reductions modulo 32 and 2

The definitions of E4, D and qj below are those of the OEIS A000521
Lean statement. This file does not assume or prove Kolberg's congruence.
-/
namespace A000521Mod32

open PowerSeries

noncomputable def D : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff n (∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24)

noncomputable def E4 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

noncomputable def qj : PowerSeries ℤ := E4 ^ 3 * invOfUnit D 1

noncomputable def S (R : Type*) [Ring R] : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 3 n : R)

theorem e4_cube_mod32 :
    PowerSeries.map (Int.castRingHom (ZMod 32)) (E4 ^ 3) =
      1 + C (16 : ZMod 32) * S (ZMod 32) := by
  let f := Int.castRingHom (ZMod 32)
  have he : PowerSeries.map f E4 = 1 + C (16 : ZMod 32) * S (ZMod 32) := by
    ext n
    rw [coeff_map, E4, coeff_mk, map_add, coeff_one, coeff_C_mul, S, coeff_mk]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, f, show (240 : ZMod 32) = 16 by decide]
  rw [map_pow, he]
  have h16 : (C (16 : ZMod 32) : PowerSeries (ZMod 32)) ^ 2 = 0 := by
    rw [← map_pow, show (16 : ZMod 32) ^ 2 = 0 by decide, map_zero]
  let a := (C (16 : ZMod 32) : PowerSeries (ZMod 32))
  let s := S (ZMod 32)
  change (1 + a * s) ^ 3 = 1 + a * s
  have ha : a ^ 2 = 0 := h16
  have h2a : 2 * a = 0 := by
    change C (2 : ZMod 32) * C (16 : ZMod 32) = 0
    rw [← map_mul, show (2 : ZMod 32) * 16 = 0 by decide, map_zero]
  calc
    (1 + a * s) ^ 3 =
        1 + a * s + (2 * a) * s + 3 * a ^ 2 * s ^ 2 + a ^ 2 * a * s ^ 3 := by ring
    _ = 1 + a * s := by rw [ha, h2a]; ring

theorem denom_coeff_one : coeff 1 D = -24 := by
  rw [D, coeff_mk, Finset.prod_range_one, pow_one, coeff_one_pow]
  norm_num [coeff_one, coeff_one_X]

theorem denom_mod16_not_supported_in_degrees_divisible_by_eight :
    coeff 1 (PowerSeries.map (Int.castRingHom (ZMod 16)) D) = 8 := by
  rw [coeff_map, denom_coeff_one]
  decide

private theorem factor_mod2 (x : PowerSeries (ZMod 2)) : (1 - x) ^ 24 = (1 - x ^ 8) ^ 3 := by
  have h2 (y : PowerSeries (ZMod 2)) : (1 - y) ^ 2 = 1 - y ^ 2 := by
    have h : (2 : PowerSeries (ZMod 2)) = 0 := by
      change C (2 : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    calc
      (1 - y) ^ 2 = 1 - y ^ 2 + 2 * (y ^ 2 - y) := by ring
      _ = 1 - y ^ 2 := by rw [h, zero_mul, add_zero]
  calc
    (1 - x) ^ 24 = ((((1 - x) ^ 2) ^ 2) ^ 2) ^ 3 := by simp only [← pow_mul]
    _ = (1 - x ^ 8) ^ 3 := by simp only [h2, ← pow_mul]

theorem denom_coeff_mod2 (n : ℕ) :
    coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) D) =
      coeff n (∏ k ∈ Finset.range n,
        (1 - X ^ ((k + 1) * 8) : PowerSeries (ZMod 2)) ^ 3) := by
  let f := Int.castRingHom (ZMod 2)
  rw [coeff_map, D, coeff_mk, ← coeff_map, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [map_pow, map_sub, map_one, map_X]
  rw [factor_mod2, ← pow_mul]

theorem qj_decompose_mod32 :
    PowerSeries.map (Int.castRingHom (ZMod 32)) qj =
      PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1) +
        C (16 : ZMod 32) *
          (S (ZMod 32) * PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) := by
  rw [qj, map_mul, e4_cube_mod32]
  ring

private def Supported8 (P : PowerSeries (ZMod 2)) : Prop :=
  ∀ n : ℕ, ¬ 8 ∣ n → coeff n P = 0

private theorem supported_one : Supported8 1 := by
  intro n hn
  rw [coeff_one, if_neg (by omega)]

private theorem supported_mul {P Q : PowerSeries (ZMod 2)}
    (hP : Supported8 P) (hQ : Supported8 Q) : Supported8 (P * Q) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hi : 8 ∣ p.1
  · have hj : ¬ 8 ∣ p.2 := by omega
    rw [hQ _ hj, mul_zero]
  · rw [hP _ hi, zero_mul]

private theorem supported_pow {P : PowerSeries (ZMod 2)}
    (hP : Supported8 P) (m : ℕ) : Supported8 (P ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using supported_one
  | succ m ih => rw [pow_succ]; exact supported_mul ih hP

private theorem supported_factor (k : ℕ) :
    Supported8 ((1 - X ^ ((k + 1) * 8) : PowerSeries (ZMod 2)) ^ 3) := by
  apply supported_pow
  intro n hn
  rw [map_sub, supported_one _ hn, coeff_X_pow, if_neg (by omega), sub_zero]

theorem denom_vanish_mod2_of_not_dvd_eight (n : ℕ) (hn : ¬ 8 ∣ n) :
    coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) D) = 0 := by
  rw [denom_coeff_mod2]
  have h (u : Finset ℕ) :
      Supported8 (∏ k ∈ u, (1 - X ^ ((k + 1) * 8) : PowerSeries (ZMod 2)) ^ 3) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using supported_one
    | @insert k u hku ih =>
      rw [Finset.prod_insert hku]
      exact supported_mul (supported_factor k) ih
  exact h _ _ hn

theorem inv_denom_vanish_mod2_of_not_dvd_eight (n : ℕ) (hn : ¬ 8 ∣ n) :
    coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) (invOfUnit D 1)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_map, coeff_invOfUnit, if_neg (by omega), map_mul, map_sum]
    suffices (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Int.castRingHom (ZMod 2)
        (if p.2 < n then coeff p.1 D * coeff p.2 (invOfUnit D 1) else 0)) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hlt : p.2 < n
    · rw [if_pos hlt, map_mul, ← coeff_map, ← coeff_map]
      by_cases hi : 8 ∣ p.1
      · have hj : ¬ 8 ∣ p.2 := by omega
        rw [ih _ hlt hj, mul_zero]
      · rw [denom_vanish_mod2_of_not_dvd_eight _ hi, zero_mul]
    · rw [if_neg hlt, map_zero]

private theorem sixteen_mul_cast_eq_zero (z : ℤ)
    (hz : (z : ZMod 2) = 0) : (16 : ZMod 32) * (z : ZMod 32) = 0 := by
  have hd : (2 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz
  obtain ⟨k, rfl⟩ := hd
  push_cast
  calc
    (16 : ZMod 32) * (2 * (k : ZMod 32)) = 32 * (k : ZMod 32) := by ring
    _ = 0 := by rw [show (32 : ZMod 32) = 0 by decide, zero_mul]

theorem correction_coeff_mod32 (n : ℕ) :
    coeff n (PowerSeries.map (Int.castRingHom (ZMod 32)) qj) =
      coeff n (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => 8 ∣ p.2),
          (16 : ZMod 32) * (coeff p.1 (S (ZMod 32)) *
            coeff p.2 (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1))) := by
  rw [qj_decompose_mod32, map_add, coeff_C_mul, coeff_mul, Finset.mul_sum]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hpf
  have hnot : ¬ 8 ∣ p.2 := fun hh => hpf (Finset.mem_filter.mpr ⟨hp, hh⟩)
  have hz := inv_denom_vanish_mod2_of_not_dvd_eight _ hnot
  rw [coeff_map] at hz ⊢
  change _ * (_ * ((coeff p.2 (invOfUnit D 1) : ℤ) : ZMod 32)) = 0
  rw [mul_left_comm, sixteen_mul_cast_eq_zero _ hz, mul_zero]

theorem numerator_degree_mod8 {n i j : ℕ} (hn : n % 8 = 1)
    (hij : i + j = n + 1) (hj : 8 ∣ j) : i % 8 = 2 := by omega

end A000521Mod32


namespace A000521SigmaParity

open ArithmeticFunction
open scoped sigma

theorem sigma_three_two_mul_odd {u : ℕ} (hu : Odd u) :
    σ 3 (2 * u) = 9 * σ 3 u := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr hu)]
  have h : σ 3 2 = 9 := by
    simpa [Finset.sum_range_succ] using
      (sigma_apply_prime_pow (k := 3) (i := 1) Nat.prime_two)
  rw [h]

theorem sigma_three_odd_mod_two {u : ℕ} (hu : Odd u) :
    σ 3 u % 2 = u.divisors.card % 2 := by
  rw [sigma_apply]
  have h : (∑ d ∈ u.divisors, d ^ 3) % 2 = (∑ _d ∈ u.divisors, (1 : ℕ)) % 2 := by
    rw [Finset.sum_nat_mod u.divisors 2 (fun d => d ^ 3)]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    have hodd : Odd d := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
      rw [hk] at hu
      exact (Nat.odd_mul.mp hu).1
    rw [Nat.pow_mod, Nat.odd_iff.mp hodd]
  simpa using h

private theorem odd_prod_iff (s : Finset ℕ) (f : ℕ → ℕ) :
    Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih => simp [Finset.prod_insert hp, Nat.odd_mul, ih]

theorem odd_card_divisors_iff_isSquare {u : ℕ} (hu : u ≠ 0) :
    Odd u.divisors.card ↔ IsSquare u := by
  rw [Nat.card_divisors hu, odd_prod_iff]
  constructor
  · intro h
    refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2), ?_⟩
    calc
      u = ∏ p ∈ u.primeFactors, p ^ u.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hu).symm
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_add]
        have ho := Nat.odd_iff.mp (h p hp)
        have he : u.factorization p = u.factorization p / 2 + u.factorization p / 2 := by omega
        exact congrArg (p ^ ·) he
  · rintro ⟨r, hr⟩ p _
    have hr0 : r ≠ 0 := by
      intro hz
      exact hu (by simpa [hz] using hr)
    rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply, Nat.odd_iff]
    omega

theorem odd_sigma_three_two_mul_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (σ 3 (2 * u)) ↔ IsSquare u := by
  have hu0 : u ≠ 0 := by have h := Nat.odd_iff.mp hu; omega
  rw [sigma_three_two_mul_odd hu,
    show Odd (9 * σ 3 u) ↔ Odd (σ 3 u) by simp [Nat.odd_mul, show Odd (9 : ℕ) by decide],
    Nat.odd_iff, sigma_three_odd_mod_two hu, ← Nat.odd_iff,
    odd_card_divisors_iff_isSquare hu0]

theorem sigma_three_parity_on_two_mod_eight {i : ℕ} (hi : i % 8 = 2) :
    σ 3 i % 2 = 1 ↔ ∃ v : ℕ, Odd v ∧ i = 2 * v ^ 2 := by
  have he : i = 2 * (i / 2) := by omega
  have ho : Odd (i / 2) := Nat.odd_iff.mpr (by omega)
  conv_lhs => rw [he, ← Nat.odd_iff, odd_sigma_three_two_mul_iff_isSquare ho]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · rw [hv, Nat.odd_mul] at ho
      exact ho.1
    · calc
        i = 2 * (i / 2) := he
        _ = 2 * v ^ 2 := by rw [hv, pow_two]
  · rintro ⟨v, _, h⟩
    refine ⟨v, ?_⟩
    rw [pow_two] at h
    omega

end A000521SigmaParity


namespace A000521Mod32

open PowerSeries

private theorem sixteen_natCast (a : ℕ) :
    (16 : ZMod 32) * (a : ZMod 32) = if a % 2 = 1 then 16 else 0 := by
  conv_lhs => rw [← Nat.mod_add_div a 2]
  push_cast
  rw [mul_add, ← mul_assoc, show (16 : ZMod 32) * 2 = 0 by decide, zero_mul, add_zero]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem correction_coeff_mod32_square_filter {n : ℕ} (hn : n % 8 = 1) :
    coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) qj) =
      coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) +
        ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun p => 8 ∣ p.2)).filter
          (fun p => Nat.sqrt (p.1 / 2) ^ 2 = p.1 / 2),
          (16 : ZMod 32) *
            coeff p.2 (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) := by
  classical
  rw [correction_coeff_mod32]
  congr 1
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := Finset.mem_filter.mp hp
  have hi := numerator_degree_mod8 hn (Finset.HasAntidiagonal.mem_antidiagonal.mp hh.1) hh.2
  have hs : (∃ v : ℕ, Odd v ∧ p.1 = 2 * v ^ 2) ↔
      Nat.sqrt (p.1 / 2) ^ 2 = p.1 / 2 := by
    constructor
    · rintro ⟨v, _, h⟩
      have hh' : p.1 / 2 = v ^ 2 := by omega
      rw [hh', Nat.sqrt_eq']
    · intro h
      refine ⟨Nat.sqrt (p.1 / 2), ?_, by omega⟩
      have hodd : Odd (p.1 / 2) := Nat.odd_iff.mpr (by omega)
      rw [← h, pow_two, Nat.odd_mul] at hodd
      exact hodd.1
  rw [S, coeff_mk, if_neg (by omega), ← mul_assoc, sixteen_natCast]
  simp only [A000521SigmaParity.sigma_three_parity_on_two_mod_eight hi, hs]
  split <;> simp

end A000521Mod32

namespace A000521CorrectionMod2

open PowerSeries
open scoped Classical

abbrev R2 := PowerSeries (ZMod 2)

noncomputable def trunc2 (d e N : ℕ) : R2 :=
  ∏ k ∈ Finset.range N, (1 - X ^ ((k + 1) * d) : R2) ^ e

private theorem factor_sub_one2 (x : R2) (e : ℕ) :
    ∃ U : R2, (1 - x) ^ e = 1 + x * U := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U - 1 - x * U, ?_⟩
    rw [pow_succ, hU]
    ring

private theorem trunc2_step (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc2 d e (N + 1)) = coeff n (trunc2 d e N) := by
  obtain ⟨U, hU⟩ := factor_sub_one2 ((X : R2) ^ ((N + 1) * d)) e
  have hlt : n < (N + 1) * d := by
    calc
      n < N + 1 := by omega
      _ = (N + 1) * 1 := by simp
      _ ≤ (N + 1) * d := Nat.mul_le_mul_left _ (by omega)
  simp only [trunc2, Finset.prod_range_succ, hU, mul_add, mul_one, map_add]
  rw [mul_left_comm, coeff_X_pow_mul', if_neg (by omega), add_zero]

noncomputable def full2 (d e : ℕ) : R2 :=
  PowerSeries.mk fun n => coeff n (trunc2 d e n)

private theorem coeff_trunc2_eq_full2 (d e N n : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    coeff n (trunc2 d e N) = coeff n (full2 d e) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  clear hn
  induction k with
  | zero => simp [full2]
  | succ k ih => rw [Nat.add_succ, trunc2_step d e _ n hd (by omega), ih]

private theorem full2_const (d e : ℕ) : constantCoeff (full2 d e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, full2, coeff_mk, trunc2, Finset.prod_range_zero]
  simp

private theorem trunc2_expand_eight (e N : ℕ) :
    trunc2 8 e N = expand 8 (by decide) (trunc2 1 e N) := by
  unfold trunc2
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp [map_pow, map_sub, ← pow_mul, Nat.mul_comm]

theorem full2_expand_eight (e : ℕ) :
    full2 8 e = expand 8 (by decide) (full2 1 e) := by
  ext n
  rw [← coeff_trunc2_eq_full2 8 e n n (by decide) le_rfl, trunc2_expand_eight,
    coeff_expand, coeff_expand]
  by_cases hn : 8 ∣ n
  · rw [if_pos hn, if_pos hn, coeff_trunc2_eq_full2 1 e n (n / 8) (by decide) (by omega)]
  · simp [hn]

theorem inv_full2_expand_eight (e : ℕ) :
    invOfUnit (full2 8 e) 1 = expand 8 (by decide) (invOfUnit (full2 1 e) 1) := by
  let f := expand 8 (by decide) (R := ZMod 2)
  change invOfUnit (full2 8 e) 1 = f (invOfUnit (full2 1 e) 1)
  have hL : invOfUnit (full2 8 e) 1 * full2 8 e = 1 :=
    invOfUnit_mul _ _ (by simpa using full2_const 8 e)
  have hR : full2 8 e * f (invOfUnit (full2 1 e) 1) = 1 := by
    rw [full2_expand_eight, ← map_mul, mul_invOfUnit, map_one]
    simpa using full2_const 1 e
  calc
    _ = invOfUnit (full2 8 e) 1 * (full2 8 e * f (invOfUnit (full2 1 e) 1)) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]

/-- Triangular number generating series modulo 2: `ψ₂(t) = ∑_{k ≥ 0} t^{k(k+1)/2}`. -/
noncomputable def psi2 : R2 :=
  PowerSeries.mk fun m =>
    if ∃ k : ℕ, k * (k + 1) / 2 = m then 1 else 0

/-- Corrected odd-square generating series in degree `(v^2 - 1)/8 = k*(k+1) = 2 * (k*(k+1)/2)`. -/
theorem expand_two_psi2_coeff (m : ℕ) :
    coeff m (expand 2 (by decide) psi2) =
      if ∃ k : ℕ, k * (k + 1) = m then 1 else 0 := by
  rw [coeff_expand]
  by_cases hm : 2 ∣ m
  · rw [if_pos hm, psi2, coeff_mk]
    have hiff : (∃ k : ℕ, k * (k + 1) / 2 = m / 2) ↔ ∃ k : ℕ, k * (k + 1) = m := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        omega
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        omega
    simp only [hiff]
  · rw [if_neg hm, if_neg]
    rintro ⟨k, rfl⟩
    exact hm (Nat.even_mul_succ_self k).two_dvd

/-- Convolution formula for the filtered sum over odd squares `2*v^2 + 8*r = n + 1`. -/
theorem filtered_sum_mod2_eq_coeff (G : R2) {n : ℕ} (hn : n % 8 = 1) :
    (∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun p => 8 ∣ p.2)).filter
      (fun p => Nat.sqrt (p.1 / 2) ^ 2 = p.1 / 2), coeff (p.2 / 8) G) =
      coeff ((n - 1) / 8) (expand 2 (by decide) psi2 * G) := by
  classical
  rw [coeff_mul]
  let N := (n - 1) / 8
  have hn_eq : n = 8 * N + 1 := by omega
  let f : ℕ × ℕ → ℕ × ℕ := fun q => (2 + 8 * q.1, 8 * q.2)
  have hsum :
      (∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun p => 8 ∣ p.2)).filter
        (fun p => Nat.sqrt (p.1 / 2) ^ 2 = p.1 / 2), coeff (p.2 / 8) G) =
      ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal N).filter (fun q => ∃ k : ℕ, k * (k + 1) = q.1),
        coeff q.2 G := by
    symm
    apply Finset.sum_nbij f
    · intro q hq
      obtain ⟨hq_ad, k, hk⟩ := Finset.mem_filter.mp hq
      have hq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq_ad
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, f]
      refine ⟨⟨by omega, ⟨q.2, by ring⟩⟩, ?_⟩
      have hv : (2 + 8 * q.1) / 2 = (2 * k + 1) ^ 2 := by
        calc
          (2 + 8 * q.1) / 2 = 1 + 4 * (k * (k + 1)) := by rw [hk]; omega
          _ = (2 * k + 1) ^ 2 := by ring
      rw [hv, Nat.sqrt_eq']
    · intro q₁ _ q₂ _ h
      have he : 2 + 8 * q₁.1 = 2 + 8 * q₂.1 ∧ 8 * q₁.2 = 8 * q₂.2 := Prod.mk.inj h
      ext <;> omega
    · intro p hp
      obtain ⟨hp', hsq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_ad, hr'⟩ := Finset.mem_filter.mp hp'
      obtain ⟨r, hr⟩ := hr'
      have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_ad
      have hodd : Odd (Nat.sqrt (p.1 / 2)) := by
        have hp1 : Odd (p.1 / 2) := Nat.odd_iff.mpr (by omega)
        rw [← hsq, pow_two, Nat.odd_mul] at hp1
        exact hp1.1
      obtain ⟨k, hk⟩ := hodd
      have hfirst : 2 + 8 * (k * (k + 1)) = p.1 := by
        calc
          2 + 8 * (k * (k + 1)) = 2 * (2 * k + 1) ^ 2 := by ring
          _ = 2 * (p.1 / 2) := by rw [← hk, hsq]
          _ = p.1 := by omega
      refine ⟨(k * (k + 1), r), ?_, Prod.ext hfirst hr.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
        change k * (k + 1) + r = N
        omega), ⟨k, rfl⟩⟩
    · intro q _
      change coeff q.2 G = coeff ((8 * q.2) / 8) G
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  rw [hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  rw [expand_two_psi2_coeff]
  split <;> simp


private theorem expand_two_eq_sq (P : R2) : expand 2 (by decide) P = P ^ 2 := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
    ext x
    exact (by decide : ∀ a : ZMod 2, a ^ 2 = a) x
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide : (2 : ℕ) ≠ 0) (f := P)
  change PowerSeries.map (frobenius (ZMod 2) 2) (expand 2 (by decide) P) = P ^ 2 at h
  rw [hf, PowerSeries.map_id] at h
  exact h

theorem correction_series_of_jacobi (hJacobi : psi2 = full2 1 3) :
    expand 2 (by decide) psi2 * invOfUnit (full2 1 3) 1 = psi2 := by
  rw [expand_two_eq_sq, pow_two, mul_assoc]
  have h : psi2 * invOfUnit (full2 1 3) 1 = 1 := by
    rw [hJacobi, mul_invOfUnit]
    simpa using full2_const 1 3
  rw [h, mul_one]

theorem filtered_sum_mod2_of_jacobi (hJacobi : psi2 = full2 1 3)
    {n : ℕ} (hn : n % 8 = 1) :
    (∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun p => 8 ∣ p.2)).filter
      (fun p => Nat.sqrt (p.1 / 2) ^ 2 = p.1 / 2),
      coeff (p.2 / 8) (invOfUnit (full2 1 3) 1)) =
      if IsSquare n then 1 else 0 := by
  rw [filtered_sum_mod2_eq_coeff _ hn, correction_series_of_jacobi hJacobi, psi2, coeff_mk]
  have he : (∃ k : ℕ, k * (k + 1) / 2 = (n - 1) / 8) ↔ IsSquare n := by
    constructor
    · rintro ⟨k, hk⟩
      have hh := (Nat.even_mul_succ_self k).two_dvd
      have hpoly : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      exact ⟨2 * k + 1, by omega⟩
    · rintro ⟨v, hv⟩
      have ho : Odd n := Nat.odd_iff.mpr (by omega)
      rw [hv, Nat.odd_mul] at ho
      obtain ⟨k, hk⟩ := ho.1
      refine ⟨k, ?_⟩
      have hpoly : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk] at hv
      have hh := (Nat.even_mul_succ_self k).two_dvd
      omega
  simp only [he]

end A000521CorrectionMod2



namespace A000521CorrectionMod2

open PowerSeries A000521Mod32
open scoped Classical

theorem denom_map_mod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) D = full2 8 3 := by
  ext n
  rw [full2, coeff_mk, trunc2]
  exact denom_coeff_mod2 n

theorem inv_denom_map_mod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (invOfUnit D 1) =
      expand 8 (by decide) (invOfUnit (full2 1 3) 1) := by
  rw [← inv_full2_expand_eight]
  let f := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hD : D * invOfUnit D 1 = 1 := by
    apply mul_invOfUnit
    rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk, Finset.prod_range_zero]
    simp
  have hL : f (invOfUnit D 1) * full2 8 3 = 1 := by
    have hh := congrArg f hD
    change f (D * invOfUnit D 1) = f 1 at hh
    rw [map_mul, map_one, denom_map_mod2] at hh
    rwa [mul_comm] at hh
  have hR : full2 8 3 * invOfUnit (full2 8 3) 1 = 1 :=
    mul_invOfUnit _ _ (by simpa using full2_const 8 3)
  change f (invOfUnit D 1) = _
  calc
    _ = f (invOfUnit D 1) * (full2 8 3 * invOfUnit (full2 8 3) 1) := by rw [hR, mul_one]
    _ = _ := by rw [← mul_assoc, hL, one_mul]

private def reduce2 : ZMod 32 →+* ZMod 2 := ZMod.castHom (by decide) _

noncomputable def scaleParity : ZMod 2 →+ ZMod 32 where
  toFun x := 16 * (x.val : ZMod 32)
  map_zero' := by decide
  map_add' := by decide

private theorem scale_reduce (x : ZMod 32) : scaleParity (reduce2 x) = 16 * x :=
  (by decide : ∀ a : ZMod 32, scaleParity (reduce2 a) = 16 * a) x

theorem correction_coeff_mod32_convolution {n : ℕ} (hn : n % 8 = 1) :
    coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) qj) =
      coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) +
        scaleParity (coeff ((n - 1) / 8) ((expand 2 (by decide) psi2) *
          invOfUnit (full2 1 3) 1)) := by
  rw [correction_coeff_mod32_square_filter hn, ← filtered_sum_mod2_eq_coeff _ hn, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have h8 : 8 ∣ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hc : reduce2 (coeff p.2 (PowerSeries.map (Int.castRingHom (ZMod 32))
      (invOfUnit D 1))) = coeff (p.2 / 8) (invOfUnit (full2 1 3) 1) := by
    calc
      _ = coeff p.2 (PowerSeries.map (Int.castRingHom (ZMod 2)) (invOfUnit D 1)) := by
        simp only [coeff_map]
        change reduce2 ((coeff p.2 (invOfUnit D 1) : ℤ) : ZMod 32) = _
        rw [map_intCast]
        rfl
      _ = _ := by rw [inv_denom_map_mod2, coeff_expand, if_pos h8]
  rw [← hc, scale_reduce]

theorem correction_coeff_mod32_of_jacobi (hJacobi : psi2 = full2 1 3)
    {n : ℕ} (hn : n % 8 = 1) :
    coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) qj) =
      coeff (n + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) +
        (if IsSquare n then 16 else 0) := by
  rw [correction_coeff_mod32_convolution hn, ← filtered_sum_mod2_eq_coeff _ hn,
    filtered_sum_mod2_of_jacobi hJacobi hn]
  split
  · rw [show scaleParity 1 = 16 by decide]
  · rw [map_zero]


theorem correction_coeff_odd_eighth_of_jacobi (hJacobi : psi2 = full2 1 3)
    {s : ℕ} (hs : Odd s) :
    coeff (s ^ 8 + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) qj) =
      coeff (s ^ 8 + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit D 1)) + 16 := by
  have hn : s ^ 8 % 8 = 1 := by
    have hh := Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have hf : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
    exact hf ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have he : IsSquare (s ^ 8) := ⟨s ^ 4, by rw [← pow_add]⟩
  rw [correction_coeff_mod32_of_jacobi hJacobi hn, if_pos he]

end A000521CorrectionMod2









/-!
# OEIS A000521: an odd eighth-power family

The reduction below is conditional on Kolberg's coefficient congruence, as
stated in equation (2.2) of Michael Griffin, Divisibility Properties of
Coefficients of Weight 0 Weakly Holomorphic Modular Forms:
https://mjgriffinmath.com/wp-content/uploads/2024/10/WHMF.pdf#page=3
-/

namespace OMA.A000521PerfectPowers

private theorem odd_pow_sum (x : ZMod 8) (hx : x.val % 2 = 1) (a : ℕ) :
    (∑ j ∈ Finset.range (a * 8 + 1), (x ^ 7) ^ j) = 1 := by
  have hb : (∑ j ∈ Finset.range 8, (x ^ 7) ^ j) = 0 :=
    (by decide : ∀ t : ZMod 8, t.val % 2 = 1 →
      (∑ j ∈ Finset.range 8, (t ^ 7) ^ j) = 0) x hx
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) * 8 + 1 = (a * 8 + 1) + 8 by omega, Finset.sum_range_add, ih]
    suffices (∑ j ∈ Finset.range 8, (x ^ 7) ^ (a * 8 + 1 + j)) = 0 by simp [this]
    simp_rw [pow_add (x ^ 7) (a * 8 + 1)]
    rw [← Finset.mul_sum, hb, mul_zero]

theorem sigma7_odd_eighth_mod8 (s : ℕ) (hs : Odd s) :
    (ArithmeticFunction.sigma 7 (s ^ 8) : ZMod 8) = 1 := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hs
  | one => simp
  | prime_pow p a hp ha =>
    have hpodd : p % 2 = 1 := by
      have hh := Nat.odd_iff.mp hs
      rw [Nat.pow_mod] at hh
      by_contra hn
      have hzero : p % 2 = 0 := by omega
      simp [hzero, ha.ne'] at hh
    have hv : (p : ZMod 8).val % 2 = 1 := by
      rw [ZMod.val_natCast]
      omega
    rw [← pow_mul, ArithmeticFunction.sigma_apply_prime_pow hp, Nat.cast_sum]
    simp_rw [Nat.cast_pow, mul_comm _ 7, pow_mul]
    exact odd_pow_sum (p : ZMod 8) hv a
  | coprime a b ha1 hb1 hab iha ihb =>
    have ha : Odd a := by
      have h := Nat.odd_iff.mp hs
      rw [Nat.mul_mod] at h
      by_contra hn
      have hz : a % 2 = 0 := by rw [Nat.odd_iff] at hn; omega
      simp [hz] at h
    have hb : Odd b := by
      have h := Nat.odd_iff.mp hs
      rw [Nat.mul_mod] at h
      by_contra hn
      have hz : b % 2 = 0 := by rw [Nat.odd_iff] at hn; omega
      simp [hz] at h
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hab.pow _ _),
      Nat.cast_mul, iha ha, ihb hb, one_mul]

theorem not_pow_of_mod32_eq_twenty {a : ℤ} (ha : a % 32 = 20)
    (y : ℤ) (m : ℕ) (hm : 2 ≤ m) : a ≠ y ^ m := by
  intro h
  by_cases htwo : m = 2
  · subst m
    have hc : (a : ZMod 32) = (20 : ℤ) := (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by simpa using ha)
    rw [h, Int.cast_pow] at hc
    exact (by decide : ∀ z : ZMod 32, z ^ 2 ≠ 20) (y : ZMod 32) hc
  · have hy : (2 : ℤ) ∣ y := Int.prime_two.dvd_of_dvd_pow (n := m) (by rw [← h]; omega)
    obtain ⟨z, rfl⟩ := hy
    have hd : (8 : ℤ) ∣ ((2 * z) ^ m) := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 + k := ⟨m - 3, by omega⟩
      rw [hk, pow_add, mul_pow]
      exact ⟨z ^ 3 * (2 * z) ^ k, by ring⟩
    rw [← h] at hd
    omega

/-- Kolberg's congruence is a hypothesis, not a local axiom. -/
theorem not_perfect_power_odd_eighth_of_kolberg
    (c : ℕ → ℤ)
    (kolberg : ∀ n : ℕ, n % 8 = 1 →
      c n ≡ 20 * (ArithmeticFunction.sigma 7 n : ℤ) [ZMOD 128])
    (s : ℕ) (hs : Odd s) (y : ℤ) (m : ℕ) (hm : 2 ≤ m) :
    c (s ^ 8) ≠ y ^ m := by
  have hs8 : s ^ 8 % 8 = 1 := by
    have hh := Nat.odd_iff.mp hs
    rw [Nat.pow_mod]
    have hfin : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
    exact hfin ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have hσ := congrArg ZMod.val (sigma7_odd_eighth_mod8 s hs)
  rw [ZMod.val_natCast] at hσ
  change ArithmeticFunction.sigma 7 (s ^ 8) % 8 = 1 at hσ
  have hk := kolberg _ hs8
  change c (s ^ 8) % 128 = (20 * (ArithmeticFunction.sigma 7 (s ^ 8) : ℤ)) % 128 at hk
  have hz : (ArithmeticFunction.sigma 7 (s ^ 8) : ℤ) % 8 = 1 := by exact_mod_cast hσ
  exact not_pow_of_mod32_eq_twenty (by omega) y m hm

/-- The non-existence form matches the perfect-power clause of OEIS A000521. -/
theorem no_perfect_power_odd_eighth_of_kolberg
    (c : ℕ → ℤ)
    (kolberg : ∀ n : ℕ, n % 8 = 1 →
      c n ≡ 20 * (ArithmeticFunction.sigma 7 n : ℤ) [ZMOD 128])
    (s : ℕ) (hs : Odd s) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ c (s ^ 8) = y ^ m := by
  rintro ⟨y, m, hm, he⟩
  exact not_perfect_power_odd_eighth_of_kolberg c kolberg s hs y m hm he

end OMA.A000521PerfectPowers


namespace A000521OddEighthAssembly

open PowerSeries

private theorem odd_pow_eight_mod8 {s : ℕ} (hs : Odd s) : s ^ 8 % 8 = 1 := by
  have hh := Nat.odd_iff.mp hs
  rw [Nat.pow_mod]
  have hf : ∀ x : Fin 8, x.val % 2 = 1 → x.val ^ 8 % 8 = 1 := by decide
  exact hf ⟨s % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)

theorem odd_eighth_main_scalar {m : ℕ} (hm : m % 4 = 1) :
    (2 * (m : ZMod 32) + 1) * 12 = 4 := by
  have h : ((((2 * m + 1) * 12 : ℕ)) : ZMod 32) = (4 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff' _ 4 32).mpr (by omega)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

/-- All four remaining mathematical inputs are explicit. Neither assembly lemma is assumed. -/
theorem coeff_odd_eighth_mod32
    (hGauss : A000521Mod32Denominator.GaussMod32)
    (hFour : A000521Mod32LogDerivative.FourSquaresMod32)
    (hJacobi : A000521CorrectionMod2.psi2 = A000521CorrectionMod2.full2 1 3)
    {s : ℕ} (hs : Odd s)
    (hG12 : coeff ((s ^ 8 + 1) / 2) A000521Mod32LogDerivative.G = 12) :
    coeff (s ^ 8 + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) A000521Mod32.qj) = 20 := by
  let m := (s ^ 8 + 1) / 2
  have hs8 := odd_pow_eight_mod8 hs
  have hm : 2 * m = s ^ 8 + 1 := by dsimp [m]; omega
  have hm4 : m % 4 = 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hc : coeff (s ^ 8 + 1)
      (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit A000521Mod32.D 1)) = 4 := by
    change coeff (s ^ 8 + 1)
      (PowerSeries.map (Int.castRingHom (ZMod 32)) (invOfUnit A000521Mod32Denominator.D 1)) = 4
    rw [← hm, A000521Mod32LogDerivative.inv_denom_main_coeff_odd hGauss hFour hmOdd]
    change (2 * (m : ZMod 32) + 1) * coeff ((s ^ 8 + 1) / 2) A000521Mod32LogDerivative.G = 4
    rw [hG12, odd_eighth_main_scalar hm4]
  rw [A000521CorrectionMod2.correction_coeff_odd_eighth_of_jacobi hJacobi hs, hc]
  decide

theorem no_perfect_power_odd_eighth
    (hGauss : A000521Mod32Denominator.GaussMod32)
    (hFour : A000521Mod32LogDerivative.FourSquaresMod32)
    (hJacobi : A000521CorrectionMod2.psi2 = A000521CorrectionMod2.full2 1 3)
    {s : ℕ} (hs : Odd s)
    (hG12 : coeff ((s ^ 8 + 1) / 2) A000521Mod32LogDerivative.G = 12) :
    ¬ ∃ (y : ℤ) (k : ℕ), 2 ≤ k ∧ coeff (s ^ 8 + 1) A000521Mod32.qj = y ^ k := by
  rintro ⟨y, k, hk, he⟩
  have h := coeff_odd_eighth_mod32 hGauss hFour hJacobi hs hG12
  rw [coeff_map] at h
  have hmod : coeff (s ^ 8 + 1) A000521Mod32.qj % 32 = 20 :=
    (ZMod.intCast_eq_intCast_iff' _ 20 32).mp h
  exact OMA.A000521PerfectPowers.not_pow_of_mod32_eq_twenty hmod y k hk he

end A000521OddEighthAssembly

/-
Includes Axiom Math's MIT-licensed Jacobi triple product proof, ported to Lean 4.33.1.
Upstream: https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/main/jacobi-triple-product/solution.lean
Git blob: 586a805a07b19a68f8bf1acf0ad0f69f465d0dd9

MIT License

Copyright (c) 2026 Axiom Math.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 300000

noncomputable def qPochhammerInf {R : Type*} [TopologicalSpace R] [CommRing R] (a q : R) : R :=
  ∏'[SummationFilter.conditional ℕ] i, (1 - a * q ^ i)

abbrev R := PowerSeries (LaurentPolynomial ℤ)

noncomputable abbrev a : R := .C (.T 1)
noncomputable abbrev aI : R := .C (.T (-1))
noncomputable abbrev q : R := .X

instance : UniformSpace (LaurentPolynomial ℤ) := ⊥

open scoped PowerSeries.WithPiTopology in
noncomputable def lhs : R :=
  qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) *
    qPochhammerInf (-q * aI) (q ^ 2)

open scoped PowerSeries.WithPiTopology in
noncomputable def rhs : R :=
  ∑' m : ℤ, .C (.T m) * q ^ m.natAbs ^ 2

noncomputable abbrev ι : R →+* HahnSeries ℤ (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)

noncomputable def qPoch {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) : R' :=
  ∏ i ∈ Finset.range n, (1 - A * Q ^ i)

noncomputable abbrev piTop : TopologicalSpace R :=
  PowerSeries.WithPiTopology.instTopologicalSpace (LaurentPolynomial ℤ)

open PowerSeries

noncomputable def qBinom (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)

lemma qBinom_eq_zero_of_lt (Q : R) : ∀ {n k : ℕ}, n < k → qBinom Q n k = 0
  | 0, _ + 1, _ => by simp [qBinom]
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [qBinom, qBinom_eq_zero_of_lt Q (by omega : n < k),
        qBinom_eq_zero_of_lt Q (by omega : n < k + 1)]
    simp

@[simp] lemma qBinom_self (Q : R) : ∀ n, qBinom Q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom, qBinom_self Q n, qBinom_eq_zero_of_lt Q (by omega)]
    simp

lemma qPoch_succ {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    qPoch A Q (n + 1) = (1 - A) * qPoch (A * Q) Q n := by
  simp only [qPoch]
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  exact congr_arg ((1 - A) * ·) (Finset.prod_congr rfl fun i _ => by ring)

lemma distribute_one_sub_A (A Q : R) (n : ℕ) :
    (1 - A) * ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [show (1 - A) = 1 + (-A) by ring, add_mul, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (k + 1).choose 2 = k + k.choose 2 by simp [Nat.choose_succ_succ],
        pow_add, ← pow_add, pow_succ']
    ring

lemma split_S1 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    1 + ∑ k ∈ Finset.range n,
      qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [Finset.sum_range_succ', show qBinom Q n 0 * (-A) ^ 0 * Q ^ 0 * Q ^ (0 : ℕ).choose 2 = 1
    by simp [qBinom], add_comm]

lemma split_S2 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    (∑ k ∈ Finset.range n,
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 := by
  rw [Finset.sum_range_succ]
  simp [qBinom_self]

lemma combine_summand (A Q : R) (n k : ℕ) :
    qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 +
    qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  show _ = (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) * _ * _
  ring

lemma combine_inner_sums (A Q : R) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (∑ k ∈ Finset.range n,
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) =
    ∑ k ∈ Finset.range n,
      qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => combine_summand A Q n k

lemma reassemble_sum (A Q : R) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n,
      qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [Finset.sum_range_succ]
  simp only [qBinom_self, one_mul]
  rw [Finset.sum_range_succ']
  simp only [qBinom, pow_zero, one_mul]
  norm_num
  ring

lemma combine_sums (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [split_S1, split_S2]
  set S1' := ∑ k ∈ Finset.range n,
    qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2
  set S2' := ∑ k ∈ Finset.range n,
    qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2
  set last := (-A) ^ (n + 1) * Q ^ (n + 1).choose 2
  rw [show 1 + S1' + (S2' + last) = 1 + (S1' + S2') + last by ring, combine_inner_sums]
  exact reassemble_sum A Q n

lemma qBinom_theorem_succ (A Q : R) (n : ℕ)
    (ih : ∀ (A' : R), qPoch A' Q n =
      ∑ k ∈ Finset.range (n + 1), qBinom Q n k * (-A') ^ k * Q ^ k.choose 2) :
    qPoch A Q (n + 1) =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [qPoch_succ, ih (A * Q)]
  have key : ∀ k, qBinom Q n k * (-(A * Q)) ^ k * Q ^ k.choose 2 =
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 := by
    intro k
    rw [show -(A * Q) = -A * Q from (neg_mul A Q).symm, mul_pow]
    ring
  simp_rw [key]
  rw [distribute_one_sub_A, combine_sums]

lemma qBinom_theorem (A Q : R) (n : ℕ) :
    qPoch A Q n =
    ∑ k ∈ Finset.range (n + 1), qBinom Q n k * (-A) ^ k * Q ^ k.choose 2 := by
  induction n generalizing A with
  | zero => simp [qPoch, qBinom]
  | succ n ih => exact qBinom_theorem_succ A Q n ih

lemma order_q_pow_ge (m : ℕ) : (m : ℕ∞) ≤ (q ^ m : R).order := by simp

lemma order_lower_bound (x : R) (i : ℕ) :
    (-x * q).order + 2 * i ≤ ((-x * q) * (q ^ 2) ^ i).order :=
  calc (-x * q).order + 2 * (i : ℕ∞)
      _ ≤ (-x * q).order + (q ^ (2 * i) : R).order := by
          gcongr
          exact order_q_pow_ge (2 * i)
      _ ≤ (-x * q).order + ((q ^ 2) ^ i : R).order := by rw [pow_mul]
      _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma enat_two_mul_tendsto_top :
    Filter.Tendsto (fun i : ℕ => 2 * (i : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with i hi
  exact ENat.natCast_lt_natCast.mpr (by nlinarith)

lemma enat_add_two_mul_tendsto_top (c : ℕ∞) :
    Filter.Tendsto (fun i : ℕ => c + 2 * (i : ℕ∞)) Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' enat_two_mul_tendsto_top
    (fun _ => le_add_of_nonneg_left (zero_le))

lemma order_neg_factor_tendsto_top (x : R) : letI := piTop;
    Filter.Tendsto (fun i => ((-x * q) * (q ^ 2) ^ i).order) Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' (enat_add_two_mul_tendsto_top (-x * q).order)
    (fun i => order_lower_bound x i)

lemma order_neg_q_aI_tendsto_top :
    Filter.Tendsto (fun n => ((-q * aI) * (q ^ 2) ^ n).order) Filter.atTop (nhds ⊤) := by
  simp_rw [show (-q * aI : R) = -aI * q by ring]
  exact tendsto_nhds_top_mono'
    (enat_add_two_mul_tendsto_top ((-aI * q).order)) (fun i => order_lower_bound aI i)

lemma factors_multipliable (x : R) : letI := piTop;
    Multipliable (fun i => 1 - (-x * q) * (q ^ 2) ^ i : ℕ → R) := by
  letI := piTop
  rw [show (fun i => 1 - (-x * q) * (q ^ 2) ^ i : ℕ → R) =
      (fun i => 1 + (-((-x * q) * (q ^ 2) ^ i))) from funext fun i => by ring_nf]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simp_rw [PowerSeries.order_neg]
  exact order_neg_factor_tendsto_top x

lemma qPochhammerInf_eq_tprod (a Q : R)
    (hm : letI := piTop; Multipliable (fun n ↦ 1 - a * Q ^ n)) : letI := piTop;
    qPochhammerInf a Q = ∏' n, (1 - a * Q ^ n) := by
  letI := piTop
  haveI : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  exact tprod_eq_of_multipliable_unconditional hm

lemma qPoch_split (A Q : R) (n k : ℕ) :
    qPoch A Q (n + k) = qPoch A Q n * qPoch (A * Q ^ n) Q k := by
  rw [qPoch, qPoch, qPoch, Finset.prod_range_add]
  simp [pow_add, mul_assoc]

lemma factor_coeff_eq_ite (x : R) (j i : ℕ) (hji : j < 1 + 2 * i) :
    (1 - (-x * q) * (q ^ 2) ^ i : R).coeff j = if j = 0 then 1 else 0 := by
  have h_key : ∀ (x : R) (k : ℕ), j < k → (x * q ^ k).coeff j = 0 :=
    fun _ _ h => by grind only [coeff_mul_X_pow']
  have h_expr : (-x * q : R) * (q ^ 2 : R) ^ i = -x * (q : R) ^ (2 * i + 1 : ℕ) := by ring
  simp_all [show j < 2 * i + 1 by nlinarith]

lemma antidiag_sum_eq (f g : R) (m : ℕ)
    (hg : ∀ j ≤ m, g.coeff j = if j = 0 then 1 else 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, f.coeff p.1 * g.coeff p.2 = f.coeff m := by
  rw [Finset.sum_eq_single_of_mem (m, 0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))
    (fun b hb hne => ?_)]
  · simp [hg 0 (Nat.zero_le m)]
  · have hb_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    rw [hg b.2 (by omega), if_neg (fun h => hne (by ext <;> simp_all)), mul_zero]

lemma tail_factor_delta (x : R) (m n : ℕ) (hmn : m < n) (i : ℕ)
    (j : ℕ) (hj : j ≤ m) :
    ((1 - ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i : R)).coeff j =
    if j = 0 then 1 else 0 := by
  rw [show ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i = (-x * q) * (q ^ 2) ^ (n + i) by ring]
  exact factor_coeff_eq_ite x j (n + i) (by omega)

lemma coeff_mul_of_trunc_one (f g : R) (m : ℕ)
    (hg : ∀ j ≤ m, g.coeff j = if j = 0 then 1 else 0) :
    (f * g).coeff m = f.coeff m := by
  rw [PowerSeries.coeff_mul]
  exact antidiag_sum_eq f g m hg

lemma prod_coeff_delta (m : ℕ) (f : ℕ → R) (k : ℕ)
    (hf : ∀ i < k, ∀ j ≤ m, (f i).coeff j = if j = 0 then 1 else 0)
    (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ Finset.range k, f i).coeff j = if j = 0 then 1 else 0 := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ,
      coeff_mul_of_trunc_one _ _ j (fun j' hj' => hf k (Nat.lt_succ_self k) j' (le_trans hj' hj))]
    exact ih (fun i hi j' hj' => hf i (Nat.lt_succ_of_lt hi) j' hj')

lemma tail_coeff_eq_ite (x : R) (m n k : ℕ) (hmn : m < n) (j : ℕ) (hj : j ≤ m) :
    (qPoch ((-x * q) * (q ^ 2) ^ n) (q ^ 2) k : R).coeff j =
    if j = 0 then 1 else 0 := by
  unfold qPoch
  exact prod_coeff_delta m (fun i => 1 - ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i) k
    (fun i _hi j hj => tail_factor_delta x m n hmn i j hj) j hj

lemma partial_prods_coeff_stable (x : R) (m n n' : ℕ) (hmn : m < n) (hnn' : n ≤ n') :
    (qPoch (-x * q) (q ^ 2) n' : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnn'
  rw [qPoch_split]
  exact coeff_mul_of_trunc_one _ _ m (tail_coeff_eq_ite x m n k hmn)

lemma coeff_tprod_eq_coeff_qPoch (x : R) (m n : ℕ) (hmn : m < n) :
    letI := piTop
    ((∏' i, (1 - (-x * q) * (q ^ 2) ^ i : R)) : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  letI := piTop
  exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto
      (LaurentPolynomial ℤ) _ _ _).mp (factors_multipliable x).tendsto_prod_tprod_nat m)
    (tendsto_atTop_of_eventually_const (i₀ := n) (fun k hk =>
      partial_prods_coeff_stable x m n k hmn hk))

lemma lhs_coeff_stable (x : R) (m n : ℕ) (hmn : m < n) :
    letI := piTop
    (qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  rw [qPochhammerInf_eq_tprod (-x * q) (q ^ 2) (factors_multipliable x)]
  exact coeff_tprod_eq_coeff_qPoch x m n hmn

lemma exponent_simp (x : R) (k : ℕ) :
    (-(-x * q)) ^ k * (q ^ 2) ^ k.choose 2 = q ^ (k ^ 2) * x ^ k := by
  have h1 : k + 2 * k.choose 2 = k ^ 2 := by
    have : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> simp [hm] <;> ring_nf <;> omega
    rw [Nat.choose_two_right, Nat.mul_div_cancel' this]
    rcases k with _ | n
    · simp [sq]
    · simp [sq]
      ring
  rw [show (-(-x * q)) ^ k = (x * q) ^ k by simp [neg_neg], mul_pow,
      show (q ^ 2) ^ k.choose 2 = q ^ (2 * k.choose 2) by rw [← pow_mul],
      mul_assoc, ← pow_add, h1]
  ring

lemma qbinom_sum_rewrite (x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(-x * q)) ^ k * (q ^ 2) ^ k.choose 2 =
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (q ^ (k ^ 2) * x ^ k) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, exponent_simp]

lemma constantCoeff_qPoch_eq_one (k : ℕ) :
    PowerSeries.constantCoeff (qPoch (q ^ 2) (q ^ 2) k : R) = 1 := by
  simp [qPoch, map_prod, map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X]

lemma order_product_ge (x : R) (k : ℕ) :
    (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).order := by
  rw [mul_assoc]
  calc (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) : R).order := order_q_pow_ge _
    _ ≤ (q ^ (k ^ 2) : R).order + ((x ^ k : R).order +
        (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).order) :=
        le_add_of_nonneg_right (by positivity)
    _ ≤ _ := le_trans (by
        gcongr
        exact PowerSeries.le_order_mul ..) (PowerSeries.le_order_mul ..)

lemma tendsto_sq_enat_atTop :
    Filter.Tendsto (fun k : ℕ => (↑(k ^ 2) : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
  exact_mod_cast show (n : ℕ) < k ^ 2 by nlinarith

lemma series_summable (x : R) : letI := piTop;
    Summable fun k : ℕ => q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' tendsto_sq_enat_atTop (fun k => order_product_ge x k))

lemma rhs_coeff_finite (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  letI := piTop
  rw [(series_summable x).map_tsum (PowerSeries.coeff m)
    (PowerSeries.WithPiTopology.continuous_coeff _ m)]
  exact tsum_eq_sum fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    exact PowerSeries.coeff_of_lt_order _
      (lt_of_lt_of_le (by exact_mod_cast show m < k ^ 2 by nlinarith) (order_product_ge x k))

lemma qPoch_succ' {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    qPoch A Q (n + 1) = qPoch A Q n * (1 - A * Q ^ n) := by
  simp [qPoch, Finset.prod_range_succ, mul_comm]

lemma algebraic_identity (Q : R) (n k : ℕ) (hk : k < n) :
    (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n := by
  have h1 : Q ^ (k + 1) * (Q * Q ^ (n - (k + 1))) = Q ^ (n + 1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [show Q * Q ^ k = Q ^ (k + 1) by rw [← pow_succ'],
    show Q * Q ^ n = Q ^ (n + 1) by rw [← pow_succ'],
    show Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = Q ^ (k + 1) - Q ^ (n + 1) by
      rw [mul_sub, mul_one, h1]]
  ring

lemma ring_rearrangement (Q : R) (n k : ℕ)
    (P_n P_k P_nk1 a b : R)
    (ih1 : a * P_k * (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) = P_n)
    (ih2 : b * (P_k * (1 - Q * Q ^ k)) * P_nk1 = P_n)
    (h_alg : (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n) :
    (a + Q ^ (k + 1) * b) *
      (P_k * (1 - Q * Q ^ k)) *
      (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) =
    P_n * (1 - Q * Q ^ n) := by
  grind

lemma qBinom_mul_qPoch_core (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n)
    (ih2 : qBinom Q n (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - (k + 1)) = qPoch Q Q n) :
    (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) *
      (qPoch Q Q k * (1 - Q * Q ^ k)) *
      (qPoch Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1)))) =
    qPoch Q Q n * (1 - Q * Q ^ n) := by
  have h_unfold_nk : qPoch Q Q (n - k) =
      qPoch Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1))) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega]
    exact qPoch_succ' Q Q (n - (k + 1))
  rw [h_unfold_nk] at ih1
  rw [qPoch_succ' Q Q k] at ih2
  exact ring_rearrangement Q n k (qPoch Q Q n) (qPoch Q Q k) (qPoch Q Q (n - (k + 1)))
    (qBinom Q n k) (qBinom Q n (k + 1)) ih1 ih2 (algebraic_identity Q n k hk)

lemma qBinom_mul_qPoch_inductive_step (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n)
    (ih2 : qBinom Q n (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - (k + 1)) = qPoch Q Q n) :
    qBinom Q (n + 1) (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - k) = qPoch Q Q (n + 1) := by
  show (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) *
    qPoch Q Q (k + 1) * qPoch Q Q (n - k) = qPoch Q Q (n + 1)
  rw [qPoch_succ' Q Q n, qPoch_succ' Q Q k,
      show n - k = (n - (k + 1)) + 1 by omega, qPoch_succ' Q Q (n - (k + 1))]
  exact qBinom_mul_qPoch_core Q n k hk ih1 ih2

lemma qBinom_mul_qPoch (Q : R) (n k : ℕ) (hkn : k ≤ n) :
    qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkn
    simp [qPoch, qBinom]
  | succ n ih =>
    match k, hkn with
    | 0, _ => simp [qBinom, qPoch]
    | k + 1, hkn =>
      have hkn' := Nat.succ_le_succ_iff.mp hkn
      obtain rfl | hk := eq_or_lt_of_le hkn'
      · simp [qBinom_self, qPoch]
      · rw [Nat.succ_sub_succ]
        exact qBinom_mul_qPoch_inductive_step Q n k hk (ih k hk.le) (ih (k + 1) hk)

lemma factor_coeff_eq_delta (m d : ℕ) (hd : m + 2 ≤ d) (j : ℕ) (hj : j ≤ m) :
    ((1 - (q : R) ^ (2 * d)) : R).coeff j = if j = 0 then 1 else 0 := by
  have h1 : ((q : R) ^ (2 * d)).coeff j = 0 := by
    have : j < 2 * d := by nlinarith
    grind only [coeff_X_pow]
  simp_all

lemma tail_qPoch_coeff_eq_ite (m k n : ℕ) (hn : m + k + 1 ≤ n) (j : ℕ) (hj : j ≤ m) :
    (qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k : R).coeff j =
    if j = 0 then 1 else 0 := by
  apply prod_coeff_delta m (fun i => 1 - q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i) k _ j hj
  intro i hi j' hj'
  show ((1 - q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i : R)).coeff j' = _
  rw [show q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i = (q : R) ^ (2 * (n - k + 1 + i)) by
    rw [← pow_mul q 2, ← pow_add, ← pow_mul q 2, ← pow_add]
    congr 1
    omega]
  exact factor_coeff_eq_delta m (n - k + 1 + i) (by omega) j' hj'

lemma coeff_tail_mul_inv (m k n : ℕ) (hn : m + k + 1 ≤ n) :
    (qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [mul_comm]
  exact coeff_mul_of_trunc_one _ _ _ (tail_qPoch_coeff_eq_ite m k n hn)

lemma order_qpow_mul_xpow_ge (x : R) (k : ℕ) :
    (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) * x ^ k : R).order :=
  le_trans (le_trans (order_q_pow_ge _) (le_add_of_nonneg_right (zero_le))) (PowerSeries.order_mul_ge _ _)

lemma lhs_term_vanishes_of_gt (x : R) (m k : ℕ) (hk : m < k) :
    (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (m : ℕ∞) < k ^ 2 := by exact_mod_cast (show m < k ^ 2 by nlinarith)
    _ ≤ 0 + (k ^ 2 : ℕ∞) := by simp
    _ ≤ (qBinom (q ^ 2) (2 * m + 1) k).order + (q ^ (k ^ 2) * x ^ k : R).order :=
        add_le_add bot_le (order_qpow_mul_xpow_ge x k)
    _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma qPoch_mul_invOfUnit_cancel (k : ℕ) :
    qPoch (q ^ 2) (q ^ 2) k * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_qPoch_eq_one])

lemma isUnit_qPoch (m : ℕ) : IsUnit (qPoch (q ^ 2) (q ^ 2) m : R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPoch_eq_one]
  exact isUnit_one

lemma qBinom_mul_qPoch_k (n k : ℕ) (hkn : k ≤ n) :
    qBinom (q ^ 2) n k * qPoch (q ^ 2) (q ^ 2) k =
    qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k := by
  have h1 := qBinom_mul_qPoch (q ^ 2) n k hkn
  have h2 := qPoch_split (q ^ 2) (q ^ 2) (n - k) k
  rw [Nat.sub_add_cancel hkn] at h2
  rw [h2] at h1
  exact (isUnit_qPoch (n - k)).mul_right_cancel (by linear_combination h1)

lemma qBinom_eq_tail_mul_inv (n k : ℕ) (hkn : k ≤ n) :
    qBinom (q ^ 2) n k =
    qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 := by
  have h := qBinom_mul_qPoch_k n k hkn
  rw [show qBinom (q ^ 2) n k = qBinom (q ^ 2) n k * qPoch (q ^ 2) (q ^ 2) k *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 by
    rw [mul_assoc, qPoch_mul_invOfUnit_cancel, mul_one], h]

lemma qBinom_coeff_eq_invOfUnit (m k n : ℕ) (_ : k ≤ m) (hn : m + k + 1 ≤ n) :
    (qBinom (q ^ 2) n k : R).coeff m =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [qBinom_eq_tail_mul_inv n k (by omega)]
  exact coeff_tail_mul_inv m k n hn

lemma qBinom_coeff_eq_invOfUnit_small (m k i : ℕ) (hk : k ≤ m) (hi : i < k)
    (_him : i ≤ m) :
    (qBinom (q ^ 2) (2 * m + 1) k : R).coeff i =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff i := by
  rw [qBinom_eq_tail_mul_inv (2 * m + 1) k (by omega)]
  exact coeff_tail_mul_inv i k (2 * m + 1) (by omega)

lemma coeff_qBinom_eq_coeff_inv_on_antidiag (m k i j : ℕ) (hk : k ≤ m)
    (hij : i + j = m) (_hj : k ^ 2 ≤ j) :
    (qBinom (q ^ 2) (2 * m + 1) k : R).coeff i =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff i := by
  by_cases hki : k ≤ i
  · exact qBinom_coeff_eq_invOfUnit i k (2 * m + 1) hki (by omega)
  · push Not at hki
    exact qBinom_coeff_eq_invOfUnit_small m k i hk hki (by omega)

lemma conv_sum_eq (x : R) (m k : ℕ) (hk : k ≤ m) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (qBinom (q ^ 2) (2 * m + 1) k : R).coeff p.1 * (q ^ (k ^ 2) * x ^ k).coeff p.2 =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff p.1 *
      (q ^ (k ^ 2) * x ^ k).coeff p.2 := by
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hj : k ^ 2 ≤ j
  · congr 1
    exact coeff_qBinom_eq_coeff_inv_on_antidiag m k i j hk hij hj
  · push Not at hj
    rw [PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast hj)
      (order_qpow_mul_xpow_ge x k)), mul_zero, mul_zero]

lemma termwise_coeff_eq (x : R) (m k : ℕ) (hk : k ≤ m) :
    (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m =
    (q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [mul_comm (q ^ (k ^ 2) * x ^ k), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact conv_sum_eq x m k hk

lemma finite_sums_agree (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1 + 1),
      (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero fun k _ => lhs_term_vanishes_of_gt x m ((m + 1) + k) (by omega), add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  exact termwise_coeff_eq x m k (by omega)

lemma euler_product_coeff (x : R) (m : ℕ) :
    letI := piTop
    (qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  letI := piTop
  rw [lhs_coeff_stable x m (2 * m + 1) (by omega), rhs_coeff_finite,
    qBinom_theorem (-x * q) (q ^ 2) (2 * m + 1), qbinom_sum_rewrite, map_sum]
  exact finite_sums_agree x m

lemma euler_product (x : R) : letI := piTop;
    qPochhammerInf (-x * q) (q ^ 2) =
    ∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 :=
  PowerSeries.ext fun m => euler_product_coeff x m

abbrev S := PowerSeries R
noncomputable abbrev t : S := PowerSeries.X
noncomputable abbrev CS : R →+* S := PowerSeries.C (R := R)
noncomputable abbrev P (m : ℕ) : R := qPoch (q ^ 2) (q ^ 2) m

noncomputable def aCoeff (ℓ : ℕ) : R :=
  (-1) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1

noncomputable def bCoeff (k : ℕ) : R :=
  (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1

noncomputable abbrev piTopS : TopologicalSpace S :=
  @PowerSeries.WithPiTopology.instTopologicalSpace R piTop

noncomputable def A_S : S := letI := piTopS; ∑' ℓ, CS (aCoeff ℓ) * t ^ ℓ

noncomputable def B_S : S := letI := piTopS; ∑' k, CS (bCoeff k) * t ^ k

lemma hasSum_CS_mul_t_pow (c : ℕ → R) :
    letI := piTopS
    HasSum (fun k => CS (c k) * t ^ k) (PowerSeries.mk c) := by
  letI : TopologicalSpace R := piTop
  letI : TopologicalSpace S := piTopS
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  convert hasSum_ite_eq d (c d) using 1 <;> try rfl
  funext k
  split_ifs <;> simp_all

lemma coeff_tsum_CS_mul_t_pow (c : ℕ → R) (n : ℕ) :
    @PowerSeries.coeff R _ n (letI := piTopS; ∑' k, CS (c k) * t ^ k) = c n := by
  letI := piTopS
  haveI : T2Space S := @PowerSeries.WithPiTopology.instT2Space R piTop
    (@PowerSeries.WithPiTopology.instT2Space (LaurentPolynomial ℤ) ⊥ inferInstance)
  rw [(hasSum_CS_mul_t_pow c).tsum_eq, PowerSeries.coeff_mk]

lemma qPoch_one_eq_zero (Q : R) {n : ℕ} (hn : 0 < n) : qPoch 1 Q n = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)

lemma constantCoeff_P_eq_one (k : ℕ) :
    PowerSeries.constantCoeff (P k) = 1 :=
  by simp [P, qPoch, map_prod, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]

lemma inv_product_eq_qBinom_mul_inv {n k : ℕ} (hkn : k ≤ n) :
    PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1 =
    qBinom (q ^ 2) n k * PowerSeries.invOfUnit (P n) 1 := by
  have hP_unit : ∀ m, IsUnit (P m) :=
    fun m ↦ PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_P_eq_one]; exact isUnit_one)
  have hcancel : ∀ m, PowerSeries.invOfUnit (P m) 1 * P m = 1 :=
    fun m ↦ PowerSeries.invOfUnit_mul _ _ (by rw [constantCoeff_P_eq_one]; rfl)
  apply (hP_unit k).mul (hP_unit (n - k)) |>.mul_right_cancel
  calc PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1 *
      (P k * P (n - k))
      = PowerSeries.invOfUnit (P (n - k)) 1 * (PowerSeries.invOfUnit (P k) 1 * P k) *
          P (n - k) := by ring
    _ = 1 := by rw [hcancel k, mul_one, hcancel (n - k)]
    _ = qBinom (q ^ 2) n k * P k * P (n - k) * PowerSeries.invOfUnit (P n) 1 := by
          rw [qBinom_mul_qPoch _ _ _ hkn, qPoch_mul_invOfUnit_cancel n]
    _ = qBinom (q ^ 2) n k * PowerSeries.invOfUnit (P n) 1 *
          (P k * P (n - k)) := by ring

lemma summand_eq {n k : ℕ} (hkn : k ≤ n) :
    aCoeff (n - k) * bCoeff k =
    (-1) ^ n * PowerSeries.invOfUnit (P n) 1 *
      (qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2) := by
  simp only [aCoeff, bCoeff]
  rw [show (-(1 : R)) ^ k = (-1 : R) ^ k by ring]
  conv_lhs => rw [show (-1 : R) ^ (n - k) * PowerSeries.invOfUnit (P (n - k)) 1 *
      ((q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1) =
      (-1) ^ (n - k) * (q ^ 2) ^ k.choose 2 *
        (PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1) by ring]
  rw [inv_product_eq_qBinom_mul_inv hkn]
  have hkk : (-1 : R) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, rfl⟩
  rw [show (-1 : R) ^ (n - k) = (-1) ^ n * (-1) ^ k by
    calc (-1 : R) ^ (n - k) = (-1) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by rw [hkk, mul_one]
      _ = _ := by rw [← mul_assoc,
          show (-1 : R) ^ (n - k) * (-1) ^ k = (-1) ^ n from
            (pow_add (-1 : R) (n - k) k).symm ▸ congrArg ((-1 : R) ^ ·) (by omega)]]
  ring

lemma antidiag_to_range_sum {n : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
    ∑ k ∈ Finset.range (n + 1), aCoeff (n - k) * bCoeff k := by
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.2 * bCoeff p.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p => aCoeff p.2 * bCoeff p.1)
  rw [h1]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => aCoeff b * bCoeff a) n

lemma sum_eq_factored {n : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
    (-1) ^ n * PowerSeries.invOfUnit (P n) 1 *
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2 := by
  rw [antidiag_to_range_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact summand_eq (by simp only [Finset.mem_range] at hk; omega)

lemma convolution_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      aCoeff p.1 * bCoeff p.2 = 0 := by
  rw [sum_eq_factored, show ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2 = qPoch 1 (q ^ 2) n
      from (qBinom_theorem 1 (q ^ 2) n).symm,
    qPoch_one_eq_zero _ hn, mul_zero]

lemma AB_eq_one_in_S : A_S * B_S = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp_rw [show ∀ n, @PowerSeries.coeff R _ n A_S = aCoeff n from coeff_tsum_CS_mul_t_pow aCoeff,
    show ∀ n, @PowerSeries.coeff R _ n B_S = bCoeff n from coeff_tsum_CS_mul_t_pow bCoeff]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [aCoeff, bCoeff, P, qPoch,
      show PowerSeries.invOfUnit (1 : R) 1 = 1 by
        have := PowerSeries.invOfUnit_mul (1 : R) 1 (by simp)
        rwa [mul_one] at this]
  · rw [if_neg (by omega), convolution_eq_zero hn]

noncomputable def eval_x_fun (x : R) : S → R :=
  fun p => letI := piTop; ∑' n, p.coeff n * x ^ n

lemma instIsTopologicalSemiringPiTop : @IsTopologicalSemiring R piTop _ :=
  WithPiTopology.instIsTopologicalSemiring (LaurentPolynomial ℤ)

lemma order_coeff_mul_pow_ge {x : R} (hx : x.constantCoeff = 0) (p : S) (n : ℕ) :
    (n : ℕ∞) ≤ ((p.coeff n) * x ^ n).order := by
  have h1 : (1 : ℕ∞) ≤ x.order :=
    Order.one_le_iff_ne_zero.mpr (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hx)
  calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • x.order := nsmul_le_nsmul_right h1 n
    _ ≤ (x ^ n).order := PowerSeries.le_order_pow x n
    _ ≤ _ := le_trans le_add_self (PowerSeries.order_mul_ge _ _)

lemma order_tendsto_top {x : R} (hx : x.constantCoeff = 0) (p : S) :
    Filter.Tendsto (fun n : ℕ => ((p.coeff n) * x ^ n).order) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro k
  rw [Filter.eventually_atTop]
  exact ⟨k + 1, fun m hm => lt_of_lt_of_le
    (by exact_mod_cast (by omega : k < m)) (order_coeff_mul_pow_ge hx p m)⟩

lemma summable_eval_series {x : R} (hx : x.constantCoeff = 0) (p : S) :
    letI := piTop; Summable (fun n => p.coeff n * x ^ n) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (order_tendsto_top hx p)

lemma laurentPoly_T3 :
    @T3Space (LaurentPolynomial ℤ) ((⊥ : UniformSpace (LaurentPolynomial ℤ)).toTopologicalSpace) :=
  { toT0Space := T4Space.instT35Space.toT0Space,
    toRegularSpace := CompletelyRegularSpace.instRegularSpace }

lemma piTop_T3 : @T3Space R piTop :=
  @instT3SpaceForall (Unit →₀ ℕ) (fun _ => LaurentPolynomial ℤ)
    (fun _ => (⊥ : UniformSpace (LaurentPolynomial ℤ)).toTopologicalSpace) (fun _ => laurentPoly_T3)

lemma tendsto_natCast_enat_atTop :
    Filter.Tendsto (fun n : ℕ => (n : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with b hb
  exact ENat.natCast_lt_natCast.mpr (by omega)

lemma exists_bound_for_order
    {f : ℕ → ℕ∞} (hf : Filter.Tendsto f Filter.atTop (nhds ⊤)) (d : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → (d : ℕ∞) < f n :=
  (ENat.tendsto_nhds_top_iff_natCast_lt.mp hf d).exists_forall_of_atTop

lemma coeff_mul_eq_zero_of_order_gt {d : ℕ} {φ ψ : R}
    (h : (d : ℕ∞) < φ.order ∨ (d : ℕ∞) < ψ.order) :
    (PowerSeries.coeff d) (φ * ψ) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (d : ℕ∞) < φ.order + ψ.order := by
        rcases h with h | h
        · exact lt_of_lt_of_le h (le_add_of_nonneg_right (zero_le))
        · exact lt_of_lt_of_le h (le_add_of_nonneg_left (zero_le))
    _ ≤ (φ * ψ).order := PowerSeries.order_mul_ge φ ψ

lemma summable_coeff_product_term {x : R} (hx : x.constantCoeff = 0)
    (p q : S) (d : ℕ) :
    Summable (fun (kl : ℕ × ℕ) =>
      (PowerSeries.coeff d)
        ((p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2))) := by
  have hp := order_tendsto_top hx p
  have hq := order_tendsto_top hx q
  obtain ⟨Np, hNp⟩ := exists_bound_for_order hp d
  obtain ⟨Nq, hNq⟩ := exists_bound_for_order hq d
  apply summable_of_ne_finset_zero (s := Finset.range Np ×ˢ Finset.range Nq)
  intro ⟨k, l⟩ hkl
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hkl
  apply coeff_mul_eq_zero_of_order_gt
  rcases hkl with hk | hl
  · exact Or.inl (hNp k hk)
  · exact Or.inr (hNq l hl)

lemma summable_product_term {x : R} (hx : x.constantCoeff = 0) (p q : S) :
    letI := piTop;
    Summable (fun (kl : ℕ × ℕ) => (p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2)) := by
  letI := piTop
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  exact summable_coeff_product_term hx p q d

lemma eval_x_mul (x : R) (hx : x.constantCoeff = 0) (p q : S) :
    eval_x_fun x (p * q) = eval_x_fun x p * eval_x_fun x q := by
  show (letI := piTop; ∑' n, (p * q).coeff n * x ^ n) =
    (letI := piTop; ∑' n, p.coeff n * x ^ n) * (letI := piTop; ∑' n, q.coeff n * x ^ n)
  letI : TopologicalSpace R := piTop
  haveI : T3Space R := piTop_T3
  haveI : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  rw [(summable_eval_series hx p).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_eval_series hx q) (summable_product_term hx p q)]
  apply tsum_congr
  intro n
  have hsimpl : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2) =
      (p.coeff kl.1 * q.coeff kl.2) * x ^ n := fun kl hkl => by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    subst hkl
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hsimpl, ← Finset.sum_mul, PowerSeries.coeff_mul]

lemma eval_x_one (x : R) (_hx : x.constantCoeff = 0) :
    eval_x_fun x 1 = 1 := by
  show letI := piTop; ∑' n, (1 : S).coeff n * x ^ n = 1
  letI := piTop
  rw [tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])]
  simp [PowerSeries.coeff_one]

lemma eval_x_tsum_coeff (x : R) (_hx : x.constantCoeff = 0) (c : ℕ → R) :
    eval_x_fun x (letI := piTopS; ∑' n, CS (c n) * t ^ n) =
    (letI := piTop; ∑' n, c n * x ^ n) := by
  show letI := piTop; ∑' d, (letI := piTopS; ∑' n, CS (c n) * t ^ n).coeff d * x ^ d =
    ∑' n, c n * x ^ n
  letI := piTop
  congr 1
  funext d
  rw [coeff_tsum_CS_mul_t_pow c d]

lemma eval_A (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    eval_x_fun x A_S =
    ∑' ℓ, (-x) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1 := by
  show letI := piTop; eval_x_fun x A_S = ∑' ℓ, (-x) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1
  rw [show A_S = (letI := piTopS; ∑' ℓ, CS (aCoeff ℓ) * t ^ ℓ) from rfl,
      eval_x_tsum_coeff x hx aCoeff]
  letI := piTop
  refine tsum_congr fun ℓ => ?_
  simp only [aCoeff]
  set_option maxRecDepth 1024 in
  rw [show (-x) ^ ℓ = (-1 : R) ^ ℓ * x ^ ℓ from neg_one_mul x ▸ mul_pow (-1) x ℓ]
  ring

lemma eval_B (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    eval_x_fun x B_S = qPochhammerInf (-x) (q ^ 2) := by
  rw [show B_S = (letI := piTopS; ∑' k, CS (bCoeff k) * t ^ k) from rfl,
      eval_x_tsum_coeff x hx bCoeff]
  obtain ⟨y, hxy⟩ := PowerSeries.X_dvd_iff.mpr hx
  show letI := piTop; (∑' k, bCoeff k * x ^ k) = qPochhammerInf (-x) (q ^ 2)
  conv_rhs => rw [show (-x : R) = -y * q by rw [hxy]; ring]
  rw [euler_product y]
  letI := piTop
  refine tsum_congr fun k => ?_
  simp only [bCoeff]
  rw [hxy]
  have h := exponent_simp y k
  set_option maxRecDepth 1024 in
  rw [show (-(-y * q)) ^ k = (y * q) ^ k by simp [neg_neg]] at h
  rw [show (PowerSeries.X * y) ^ k = (y * q) ^ k by show (q * y) ^ k = _; rw [mul_comm],
      show (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1 * (y * q) ^ k =
        (y * q) ^ k * (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1 by ring, h]

lemma euler_inverse (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    (∑' ℓ : ℕ, (-x) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) *
    qPochhammerInf (-x) (q ^ 2) = 1 := by
  have h := eval_x_mul x hx A_S B_S
  rw [AB_eq_one_in_S, eval_x_one x hx] at h
  rw [← eval_A x hx, ← eval_B x hx]
  exact h.symm

lemma factor_shift_eq (n k : ℕ) :
    (1 : R) - q ^ 2 * (q ^ 2) ^ (n + k) = 1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n := by ring

lemma multipliable_factors : letI := piTop;
    Multipliable (fun n ↦ 1 - q ^ 2 * (q ^ 2) ^ n) := by
  letI := piTop
  exact (factors_multipliable (-q) |>.congr (fun n => by simp [neg_neg]; ring))

lemma order_shifted_tendsto_top (k : ℕ) :
    Filter.Tendsto (fun n ↦ (q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n).order)
      Filter.atTop (nhds ⊤) := by
  apply tendsto_nhds_top_mono' (f := fun n => ((2 + 2 * k + 2 * n : ℕ) : ℕ∞))
  · exact (enat_add_two_mul_tendsto_top ((2 + 2 * k : ℕ) : ℕ∞)).congr
      (fun n => by push_cast; ring)
  · intro n
    show ((2 + 2 * k + 2 * n : ℕ) : ℕ∞) ≤ (q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n).order
    rw [show q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n = q ^ (2 + 2 * k + 2 * n) by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]]
    exact order_q_pow_ge _

lemma multipliable_shifted (k : ℕ) : letI := piTop;
    Multipliable (fun n ↦ 1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n) := by
  letI := piTop
  have key : Filter.Tendsto
      (fun n ↦ (-(q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n)).order) Filter.atTop (nhds ⊤) := by
    simp only [PowerSeries.order_neg]
    exact order_shifted_tendsto_top k
  convert PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    (R := LaurentPolynomial ℤ) key using 1
  all_goals first | (funext n; exact sub_eq_add_neg _ _) | (ext n; rfl)

lemma tprod_split_eq (k : ℕ) : letI := piTop;
    (∏' n, (1 - q ^ 2 * (q ^ 2) ^ n)) =
    (∏ i ∈ Finset.range k, (1 - q ^ 2 * (q ^ 2) ^ i)) *
    (∏' n, (1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n)) := by
  letI := piTop
  have hT2 : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have hCM : ContinuousMul R := instIsTopologicalSemiringPiTop.toContinuousMul
  have hshift : Multipliable (fun n ↦ (1 : R) - q ^ 2 * (q ^ 2) ^ (n + k)) :=
    (multipliable_shifted k).congr (fun n ↦ (factor_shift_eq n k).symm)
  have key := @Multipliable.prod_mul_tprod_nat_mul' R _ _ hT2 hCM
    (f := fun n ↦ 1 - q ^ 2 * (q ^ 2) ^ n) (k := k) hshift
  calc
    _ = (∏ i ∈ Finset.range k, (1 - q ^ 2 * (q ^ 2) ^ i)) *
        (∏' n, (1 - q ^ 2 * (q ^ 2) ^ (n + k))) := key.symm
    _ = _ := congrArg ((∏ i ∈ Finset.range k, (1 - q ^ 2 * (q ^ 2) ^ i)) * ·)
      (tprod_congr (fun n ↦ factor_shift_eq n k))

lemma qPochhammerInf_split (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) =
    qPoch (q ^ 2) (q ^ 2) k *
    qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) := by
  letI := piTop
  rw [qPochhammerInf_eq_tprod _ _ multipliable_factors, tprod_split_eq k,
      qPochhammerInf_eq_tprod _ _ (multipliable_shifted k)]
  rfl

lemma per_term_simplify (x : R) (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) =
    q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) := by
  letI := piTop
  rw [qPochhammerInf_split k]
  calc qPoch (q ^ 2) (q ^ 2) k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) *
        (q ^ k ^ 2 * x ^ k * (qPoch (q ^ 2) (q ^ 2) k).invOfUnit 1)
      = q ^ k ^ 2 * x ^ k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) *
        (qPoch (q ^ 2) (q ^ 2) k * (qPoch (q ^ 2) (q ^ 2) k).invOfUnit 1) := by ring
    _ = _ := by rw [qPoch_mul_invOfUnit_cancel, mul_one]

lemma product_term_coeff_vanishes (x : R) (m k : ℕ) (hk : m < k) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m = 0 := by
  apply coeff_mul_eq_zero_of_order_gt
  right
  calc (m : ℕ∞) < k := by exact_mod_cast hk
    _ ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow (by omega) k
    _ ≤ _ := order_product_ge x k

lemma summable_mul_series (x : R) : letI := piTop;
    Summable fun k : ℕ => qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) := by
  letI := piTop
  haveI := instIsTopologicalSemiringPiTop
  exact (series_summable x).mul_left _

lemma mul_tsum_eq_tsum_mul (x : R) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R) =
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R) := by
  letI := piTop
  haveI := instIsTopologicalSemiringPiTop
  haveI : @T2Space R piTop := PowerSeries.WithPiTopology.instT2Space _
  exact ((series_summable x).tsum_mul_left _).symm

lemma rhs_eq_finite_sum (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (qPochhammerInf (q ^ 2) (q ^ 2) *
        (q ^ (k ^ 2) * x ^ k *
          PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  letI := piTop
  have hcomm := (summable_mul_series x).map_tsum
    (PowerSeries.coeff m : R →ₗ[_] _).toAddMonoidHom
    (PowerSeries.WithPiTopology.continuous_coeff _ m)
  simp only [LinearMap.toAddMonoidHom_coe] at hcomm
  rw [hcomm]
  exact tsum_eq_sum (fun k hk => product_term_coeff_vanishes x m k
    (by simp only [Finset.mem_range, not_lt] at hk; omega))

lemma lhs_eq_finite_sum (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (qPochhammerInf (q ^ 2) (q ^ 2) *
        (q ^ (k ^ 2) * x ^ k *
          PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  rw [mul_tsum_eq_tsum_mul x]
  exact rhs_eq_finite_sum x m

lemma distribute_mul_tsum_coeff (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  rw [lhs_eq_finite_sum, rhs_eq_finite_sum]

lemma tsum_coeff_congr_of_per_term (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) : R).coeff m := by
  letI := piTop
  congr 1
  exact tsum_congr (fun k => per_term_simplify x k)

lemma product_sum_expansion_coeff (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) : R).coeff m := by
  letI := piTop
  rw [euler_product x, distribute_mul_tsum_coeff x m]
  exact tsum_coeff_congr_of_per_term x m

lemma product_sum_expansion (x : R) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-x * q) (q ^ 2) =
    ∑' k : ℕ, q ^ (k ^ 2) * x ^ k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) :=
  PowerSeries.ext fun m => product_sum_expansion_coeff x m

lemma extract_sign (k ℓ : ℕ) :
    (-q ^ (2 * k + 1)) ^ ℓ = (-1) ^ ℓ * q ^ (ℓ * (2 * k + 1)) := by
  rw [show (-q ^ (2 * k + 1) : R) = (-1 : R) * q ^ (2 * k + 1) by ring_nf, mul_pow,
      show (q ^ (2 * k + 1)) ^ ℓ = q ^ (ℓ * (2 * k + 1)) by rw [← pow_mul]; ring_nf]

lemma expand_shifted_product (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) =
    ∑' ℓ : ℕ, (-1) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  letI := piTop
  rw [show q ^ 2 * (q ^ 2) ^ k = q ^ (2 + 2 * k) by ring,
      show q ^ (2 + 2 * k) = -(-q ^ (2 * k + 1)) * q by
        simp only [neg_neg]; rw [show (2 + 2 * k : ℕ) = 2 * k + 1 + 1 by omega, pow_succ],
      euler_product (-q ^ (2 * k + 1))]
  exact tsum_congr fun ℓ => by
    rw [extract_sign, show q ^ (ℓ ^ 2) * ((-1 : R) ^ ℓ * q ^ (ℓ * (2 * k + 1))) =
        (-1) ^ ℓ * (q ^ (ℓ ^ 2) * q ^ (ℓ * (2 * k + 1))) by ring, ← pow_add]
    congr 1
    ring

lemma a_pow_eq_C_T (k : ℕ) :
    (a : R) ^ k = PowerSeries.C (LaurentPolynomial.T (k : ℤ)) := by
  calc (a : R) ^ k
      = (PowerSeries.C (LaurentPolynomial.T 1) : R) ^ k := rfl
    _ = PowerSeries.C ((LaurentPolynomial.T 1) ^ k) := by rw [map_pow]
    _ = _ := by rw [LaurentPolynomial.T_pow]; simp

lemma summand_term_eq (k ℓ : ℕ) :
    q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  rw [show q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * (q ^ (k ^ 2) * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ))) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 by ring_nf,
    show q ^ (k ^ 2) * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) = q ^ ((k + ℓ) ^ 2 + ℓ) by
      rw [← pow_add]
      congr 1
      ring]

lemma term_eq (k ℓ : ℕ) :
    (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 =
    q ^ (ℓ ^ 2) * (-(q ^ (1 + 2 * k))) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  have : ℓ ^ 2 + (1 + 2 * k) * ℓ = ℓ ^ 2 + ℓ + 2 * k * ℓ := by nlinarith
  have : (q : R) ^ (ℓ ^ 2) * (-(q : R) ^ (1 + 2 * k)) ^ ℓ =
      (-1 : R) ^ ℓ * (q : R) ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) := by rw [← this]; ring
  simp_all

lemma inner_series_summable (k : ℕ) :
    letI := piTop
    Summable fun ℓ : ℕ => (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  letI := piTop
  exact (series_summable (-(q ^ (1 + 2 * k))) |>.congr (fun ℓ => (term_eq k ℓ).symm))

noncomputable abbrev piUnif : UniformSpace R :=
  PowerSeries.WithPiTopology.instUniformSpace (LaurentPolynomial ℤ)

lemma distribute_into_tsum (k : ℕ) : letI := piTop;
    q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      (∑' ℓ : ℕ, (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' ℓ : ℕ,
      q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  letI := piTop
  haveI : T3Space R := piTop_T3
  haveI : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  rw [(inner_series_summable k).tsum_mul_left]

lemma summand_rewrite (k : ℕ) : letI := piTop;
    q ^ (k ^ 2) * a ^ k *
      (∑' ℓ : ℕ, (-1) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' ℓ : ℕ,
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  letI := piTop
  rw [a_pow_eq_C_T, distribute_into_tsum]
  exact tsum_congr fun ℓ => summand_term_eq k ℓ

lemma support_finset_bound (d : ℕ) :
    ∃ (S : Finset (ℕ × ℕ)), ∀ (k ℓ : ℕ),
      ((k + ℓ) ^ 2 + ℓ : ℕ) ≤ d → (k, ℓ) ∈ S :=
  ⟨Finset.range (d + 1) ×ˢ Finset.range (d + 1), fun k ℓ h => by
    simp only [Finset.mem_product, Finset.mem_range]
    constructor <;> nlinarith [Nat.zero_le k, Nat.zero_le ℓ]⟩

lemma isUnit_C_T (k : ℤ) : IsUnit (PowerSeries.C (LaurentPolynomial.T k) : R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
  exact LaurentPolynomial.isUnit_T k

lemma order_summand_ge (k ℓ : ℕ) :
    ((k + ℓ) ^ 2 + ℓ : ℕ∞) ≤
      (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
       ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order := by
  calc ((k + ℓ) ^ 2 + ℓ : ℕ∞)
      ≤ 0 + (0 + (q ^ ((k + ℓ) ^ 2 + ℓ) : R).order) := by simp
    _ ≤ (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) : R).order +
        (((-1 : R) ^ ℓ).order + (q ^ ((k + ℓ) ^ 2 + ℓ) : R).order) := by
          rw [PowerSeries.order_zero_of_unit (isUnit_C_T k),
              PowerSeries.order_zero_of_unit (IsUnit.pow ℓ (isUnit_one : IsUnit (1 : R)).neg)]
    _ ≤ _ := le_trans (by gcongr; exact PowerSeries.order_mul_ge _ _)
        (le_trans (PowerSeries.order_mul_ge _ _)
          (le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.le_order_mul ..)))

lemma coeff_summand_vanishes (k ℓ d : ℕ) (h : d < (k + ℓ) ^ 2 + ℓ) :
    (PowerSeries.coeff d)
      (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
       ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact Nat.cast_lt.mpr h |>.trans_le (order_summand_ge k ℓ)

lemma coeff_function_summable (d : ℕ) :
    Summable (fun (p : ℕ × ℕ) =>
      (PowerSeries.coeff d)
        (PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
         ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
         PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1)) := by
  obtain ⟨S, hS⟩ := support_finset_bound d
  exact summable_of_ne_finset_zero (s := S) fun ⟨k, ℓ⟩ hkl =>
    coeff_summand_vanishes k ℓ d (by contrapose! hkl; exact hS k ℓ hkl)

lemma summable_F : letI := piUnif;
    Summable (fun p : ℕ × ℕ =>
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff (LaurentPolynomial ℤ)]
  exact coeff_function_summable

lemma sum_interchange : letI := piTop;
    (∑' k : ℕ, ∑' ℓ : ℕ,
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1 := by
  letI : UniformSpace R := piUnif
  haveI : IsUniformAddGroup R := PowerSeries.WithPiTopology.instIsUniformAddGroup _
  haveI : CompleteSpace R := PowerSeries.WithPiTopology.instCompleteSpace _
  haveI : T0Space R := PowerSeries.WithPiTopology.instT0Space _
  exact summable_F.tsum_prod.symm

lemma double_sum_expansion : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) =
    ∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1 := by
  rw [show (-q * a : R) = -a * q by ring, product_sum_expansion a]
  simp_rw [expand_shifted_product]
  letI := piTop
  rw [tsum_congr (fun k => summand_rewrite k), sum_interchange]

lemma constantCoeff_q_mul_aI : (q * aI : R).constantCoeff = 0 := by
  rw [map_mul, show (q : R).constantCoeff = 0 from PowerSeries.constantCoeff_X, zero_mul]

noncomputable def F (p : ℤ × ℕ) : R :=
  PowerSeries.C (LaurentPolynomial.T p.1) *
  ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
  PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

noncomputable def G (p : ℕ × ℕ) : R :=
  PowerSeries.C (LaurentPolynomial.T (↑p.1)) *
  ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
  PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

private abbrev N_exp (j ℓ : ℕ) : ℕ := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ
private noncomputable abbrev S_hahn := HahnSeries ℤ (LaurentPolynomial ℤ)
private noncomputable def ι_hahn : R →+* S_hahn := HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)
private noncomputable def Q₀ : S_hahn := HahnSeries.single (2 : ℤ) (1 : LaurentPolynomial ℤ)
private noncomputable def A_hahn (j : ℕ) : S_hahn :=
  HahnSeries.single ((-2 * ↑j : ℤ)) (1 : LaurentPolynomial ℤ)
private noncomputable def V (ℓ : ℕ) : S_hahn :=
  ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)
private noncomputable def E_coeff (A : S_hahn) (b : ℤ) : LaurentPolynomial ℤ :=
  ∑ᶠ ℓ : ℕ, ((-A) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b

noncomputable def negReindex : ℕ × ℕ ≃ {p : ℤ × ℕ // ¬(0 ≤ p.1)} where
  toFun p := ⟨(-(↑p.1 + 1), p.2), by omega⟩
  invFun p := ((-(p.1.1 : ℤ) - 1).toNat, p.1.2)
  left_inv := by
    intro ⟨j, ℓ⟩
    simp [Int.toNat_natCast]
  right_inv := by
    intro ⟨⟨z, ℓ⟩, hz⟩
    push Not at hz
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

lemma order_first_factor_ge (m : ℤ) :
    (m.natAbs ^ 2 : ℕ∞) ≤
      (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order := by
  calc (m.natAbs ^ 2 : ℕ∞)
      ≤ 0 + (q ^ m.natAbs ^ 2 : R).order := by simp
    _ ≤ _ := by
      rw [← PowerSeries.order_zero_of_unit (isUnit_C_T m)]
      exact PowerSeries.le_order_mul ..

lemma coeff_C_T_mul_q_pow_eq_zero (d : ℕ) (m : ℤ) (hm : d < m.natAbs ^ 2) :
    (PowerSeries.coeff d) (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (↑d : ℕ∞) < ↑(m.natAbs ^ 2) := by exact_mod_cast hm
    _ ≤ (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order :=
        order_first_factor_ge m

lemma finite_natAbs_sq_le (d : ℕ) :
    {m : ℤ | m.natAbs ^ 2 ≤ d}.Finite :=
  (Set.finite_Icc (-(d : ℤ)) (d : ℤ)).subset fun m (hm : m.natAbs ^ 2 ≤ d) => by
    have habs : m.natAbs ≤ d := by nlinarith [Nat.le_self_pow (n := 2) (by omega) m.natAbs]
    constructor <;> (rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

lemma coeff_rhs_finite_support (d : ℕ) :
    (Function.support (fun m : ℤ =>
      (PowerSeries.coeff d) (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2))).Finite :=
  (finite_natAbs_sq_le d).subset fun m hm => by
    simp only [Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    exact hm (coeff_C_T_mul_q_pow_eq_zero d m h)

lemma summable_rhs_terms : letI := piTop;
    Summable (fun m : ℤ => PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) := by
  letI := piTop
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  exact fun d => summable_of_hasFiniteSupport (coeff_rhs_finite_support d)

lemma order_neg_q_aI_pow_ge (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ ((-(q * aI)) ^ ℓ : R).order := by
  calc (ℓ : ℕ∞) = ℓ • (1 : ℕ∞) := (nsmul_one ℓ).symm
    _ ≤ ℓ • ((-(q * aI) : R).order) := by
        apply nsmul_le_nsmul_right
        rw [Order.one_le_iff_ne_zero, PowerSeries.order_neg,
            PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
        exact constantCoeff_q_mul_aI
    _ ≤ ((-(q * aI)) ^ ℓ : R).order := PowerSeries.le_order_pow _ _

lemma order_E_term_ge_1 (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ ((-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order :=
  le_trans
    (le_trans (by rw [add_zero]) (add_le_add (order_neg_q_aI_pow_ge ℓ) (zero_le)))
    (PowerSeries.order_mul_ge _ _)

lemma summable_E_terms : letI := piTop;
    Summable (fun ℓ : ℕ => (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' tendsto_natCast_enat_atTop order_E_term_ge_1)

lemma order_product_term_ge (m : ℤ) (ℓ : ℕ) :
    (m.natAbs ^ 2 + ℓ : ℕ∞) ≤
      ((PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) *
       ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).order := by
  calc (m.natAbs ^ 2 + ℓ : ℕ∞)
      = (m.natAbs ^ 2 : ℕ∞) + (ℓ : ℕ∞) := by norm_cast
    _ ≤ (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order +
        ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 : R).order :=
        add_le_add (order_first_factor_ge m) (order_E_term_ge_1 ℓ)
    _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma finite_support_set (d : ℕ) :
    Set.Finite {p : ℤ × ℕ | p.1.natAbs ^ 2 + p.2 ≤ d} := by
  apply ((Set.finite_Icc (-d : ℤ) d).prod (Set.finite_Iic (α := ℕ) d)).subset
  rintro ⟨m, ℓ⟩ (h : m.natAbs ^ 2 + ℓ ≤ d)
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  have habs : m.natAbs ≤ d := by nlinarith
  exact ⟨⟨by rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega,
          by rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩, by omega⟩

lemma summable_product_terms : letI := piTop;
    Summable (fun p : ℤ × ℕ =>
      (PowerSeries.C (LaurentPolynomial.T p.1) * q ^ p.1.natAbs ^ 2) *
      ((-(q * aI)) ^ p.2 *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1)) := by
  change @Summable R (ℤ × ℕ) _ piTop _ _
  rw [show piTop = PowerSeries.WithPiTopology.instTopologicalSpace (LaurentPolynomial ℤ) from rfl,
    PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  exact (finite_support_set d).subset (fun ⟨m, ℓ⟩ hmem => by
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hmem ⊢
    by_contra h
    push Not at h
    exact hmem (PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast h) (order_product_term_ge m ℓ))))

lemma summand_rhs_E_eq (m : ℤ) (ℓ : ℕ) :
    (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) *
    ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    PowerSeries.C (LaurentPolynomial.T (m - ↑ℓ)) *
    ((-1 : R) ^ ℓ * q ^ (m.natAbs ^ 2 + ℓ)) *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  have h1 : (-(q * aI)) ^ ℓ = (-1 : R) ^ ℓ * q ^ ℓ *
      PowerSeries.C (LaurentPolynomial.T (-(ℓ : ℤ))) := by
    calc (-(q * aI)) ^ ℓ
        = (-1) ^ ℓ * (q ^ ℓ * aI ^ ℓ) := by rw [neg_pow, mul_pow]
      _ = (-1) ^ ℓ * (q ^ ℓ * PowerSeries.C (LaurentPolynomial.T (-1) ^ ℓ)) := by rw [map_pow]
      _ = _ := by rw [LaurentPolynomial.T_pow]; ring_nf
  have h2 : (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T m) *
      (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T (-(ℓ : ℤ))) =
      (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T (m - ↑ℓ)) := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    ring_nf
  rw [h1, pow_add, ← h2]
  ring

lemma rhs_product_eq_double_sum_over_Z : letI := piTop;
    rhs * (∑' ℓ : ℕ, (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  letI := piTop
  haveI := piTop_T3
  haveI := instIsTopologicalSemiringPiTop
  show rhs * _ = _
  unfold rhs
  rw [summable_rhs_terms.tsum_mul_tsum summable_E_terms summable_product_terms]
  exact tsum_congr (fun p => summand_rhs_E_eq p.1 p.2)

noncomputable def reindexEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 - ↑p.2, p.2)
  invFun p := (p.1 + ↑p.2, p.2)
  left_inv p := by simp [sub_add_cancel]
  right_inv p := by simp [add_sub_cancel_right]

private noncomputable def g : letI := piTop; ℤ × ℕ → R := fun p =>
  PowerSeries.C (LaurentPolynomial.T p.1) *
    ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

lemma lhs_eq_g_comp_reindex (p : ℤ × ℕ) :
    letI := piTop;
    (PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    g (reindexEquiv p) := by
  grind only [= g.eq_def, = reindexEquiv.eq_def, = Equiv.coe_fn_mk]

lemma reindex_Z_sum : letI := piTop;
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T p.1) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  simp_rw [lhs_eq_g_comp_reindex]
  have := @Equiv.tsum_eq R _ _ _ piTop reindexEquiv g
  exact this

lemma order_F_ge (z : ℤ) (ℓ : ℕ) :
    ((z + ↑ℓ).natAbs ^ 2 + ℓ : ℕ∞) ≤ (F (z, ℓ)).order := by
  set m := (z + ↑ℓ).natAbs ^ 2 + ℓ
  calc (m : ℕ∞) ≤ (q ^ m : R).order := order_q_pow_ge m
    _ ≤ ((-1 : R) ^ ℓ * q ^ m).order := le_trans le_add_self (PowerSeries.order_mul_ge _ _)
    _ ≤ (PowerSeries.C (LaurentPolynomial.T z) *
        ((-1 : R) ^ ℓ * q ^ m)).order := le_trans le_add_self (PowerSeries.order_mul_ge _ _)
    _ ≤ _ := le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.order_mul_ge _ _)

lemma natAbs_sq_add_tendsto_top (j : ℕ) :
    Filter.Tendsto (fun ℓ : ℕ => ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ : ℕ∞))
      Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' tendsto_natCast_enat_atTop fun ℓ =>
    show (ℓ : ℕ∞) ≤ _ by exact_mod_cast show ℓ ≤ (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ by omega

lemma order_F_neg_tendsto_top (j : ℕ) :
    Filter.Tendsto (fun ℓ : ℕ => (F (-(↑j + 1), ℓ)).order)
      Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' (natAbs_sq_add_tendsto_top j) fun ℓ =>
    by dsimp only; exact_mod_cast order_F_ge (-(↑j + 1)) ℓ

lemma inner_sum_summable (j : ℕ) : letI := piTop;
    Summable (fun ℓ : ℕ => F (-(↑j + 1), ℓ)) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (order_F_neg_tendsto_top j)

lemma finite_neg_support_set (d : ℕ) :
    Set.Finite {p : ℕ × ℕ | (-(↑p.1 + 1 : ℤ) + ↑p.2).natAbs ^ 2 + p.2 ≤ d} := by
  rw [show {p : ℕ × ℕ | (-(↑p.1 + 1 : ℤ) + ↑p.2).natAbs ^ 2 + p.2 ≤ d} =
      (fun p : ℕ × ℕ => (-(↑p.1 + 1 : ℤ) + ↑p.2, p.2)) ⁻¹'
        {p : ℤ × ℕ | p.1.natAbs ^ 2 + p.2 ≤ d} by ext ⟨j, ℓ⟩; simp]
  exact (finite_support_set d).preimage (fun ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ h => by
    simp at h; ext <;> omega)

lemma order_G_term_ge (j ℓ : ℕ) :
    (N_exp j ℓ : ℕ∞) ≤
    ((-1 : R) ^ ℓ * q ^ N_exp j ℓ *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order := by
  calc (N_exp j ℓ : ℕ∞)
      = 0 + ↑(N_exp j ℓ) := by simp
    _ ≤ ((-1 : R) ^ ℓ).order + (q ^ N_exp j ℓ).order := by
        gcongr
        · exact le_of_eq (PowerSeries.order_zero_of_unit (isUnit_neg_one.pow ℓ)).symm
        · exact order_q_pow_ge _
    _ ≤ ((-1 : R) ^ ℓ * q ^ N_exp j ℓ).order := PowerSeries.le_order_mul _ _
    _ ≤ _ := le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.le_order_mul _ _)

lemma G_summable (j : ℕ) : letI := piTop;
    Summable (fun ℓ : ℕ =>
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  letI := piTop
  exact PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' (natAbs_sq_add_tendsto_top j) (order_G_term_ge j))

lemma coeff_G_vanishes_of_lt (j ℓ d : ℕ) (h : d < N_exp j ℓ) :
    (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 :=
  PowerSeries.coeff_of_lt_order d (lt_of_lt_of_le (by exact_mod_cast h) (order_G_term_ge j ℓ))

lemma coeff_G_support_finite (j d : ℕ) :
    (Function.support fun ℓ : ℕ =>
      (PowerSeries.coeff d)
        ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
         PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).Finite := by
  apply (Set.finite_Iio (d + 1)).subset
  intro ℓ hℓ
  simp only [Set.mem_Iio]
  by_contra h_le
  push Not at h_le
  exact hℓ (coeff_G_vanishes_of_lt j ℓ d
    (lt_of_lt_of_le d.lt_succ_self (le_trans h_le (Nat.le_add_left ℓ _))))

lemma coeff_tsum_G_eq_finsum (j d : ℕ) : letI := piTop;
    (PowerSeries.coeff d) (∑' ℓ : ℕ,
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑ᶠ ℓ : ℕ, (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  letI := piTop
  rw [Summable.map_tsum (G_summable j) (PowerSeries.coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff (LaurentPolynomial ℤ) d)]
  exact tsum_eq_finsum (coeff_G_support_finite j d)

lemma ι_neg_one_pow (ℓ : ℕ) :
    ι_hahn ((-1 : R) ^ ℓ) = HahnSeries.single (0 : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  rw [map_pow, map_neg, map_one]
  rw [show (-1 : S_hahn) = HahnSeries.single (0 : ℤ) (-1 : LaurentPolynomial ℤ) by
    rw [← HahnSeries.C_apply]
    simp]
  rw [HahnSeries.single_pow, smul_zero]

lemma qPoch_last_factor_eq (ℓ : ℕ) :
    (1 : R) - q ^ 2 * (q ^ 2) ^ ℓ = 1 - q ^ (2 * (↑ℓ + 1)) := by
  have he : 2 + 2 * ℓ = 2 * (ℓ + 1) := by omega
  rw [← pow_mul, ← pow_add, he]

lemma invOfUnit_factor (ℓ : ℕ) :
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 =
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) (ℓ + 1)) 1 *
      (1 - q ^ (2 * (↑ℓ + 1))) := by
  have hcc : ∀ m, PowerSeries.constantCoeff (qPoch (q ^ 2) (q ^ 2) m : R) =
      ↑(1 : (LaurentPolynomial ℤ)ˣ) := fun m => by simp [constantCoeff_qPoch_eq_one]
  apply (isUnit_qPoch ℓ).mul_right_cancel
  rw [mul_comm (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) _,
      PowerSeries.mul_invOfUnit _ _ (hcc ℓ), mul_assoc]
  conv_rhs => rw [← qPoch_last_factor_eq]
  rw [mul_comm (1 - q ^ 2 * (q ^ 2) ^ ℓ) _, ← qPoch_succ', PowerSeries.invOfUnit_mul _ _ (hcc (ℓ + 1))]

lemma ι_factor_eq (ℓ : ℕ) :
    ι_hahn (1 - q ^ (2 * (↑ℓ + 1))) = 1 - Q₀ ^ (ℓ + 1) := by
  rw [map_sub, map_one]
  congr 1
  show (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)) (PowerSeries.X ^ (2 * (↑ℓ + 1))) = _
  rw [HahnSeries.ofPowerSeries_X_pow, show Q₀ = HahnSeries.single (2 : ℤ) 1 from rfl,
    HahnSeries.single_pow]
  simp [add_mul, mul_comm]

lemma V_recurrence (ℓ : ℕ) :
    V ℓ = V (ℓ + 1) * (1 - Q₀ ^ (ℓ + 1)) := by
  show ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) (ℓ + 1)) 1) * (1 - Q₀ ^ (ℓ + 1))
  rw [invOfUnit_factor ℓ, map_mul, ι_factor_eq]

theorem neg_A_Q₀_pow (j ℓ : ℕ) :
    (-(A_hahn j * Q₀)) ^ ℓ = (-A_hahn j) ^ ℓ * Q₀ ^ ℓ := by ring

lemma coeff_A_hahn_mul (j : ℕ) (F_arg : S_hahn) (b : ℤ) :
    (A_hahn j * F_arg).coeff b = F_arg.coeff (b + 2 * ↑j) := by
  unfold A_hahn
  conv_lhs => rw [show b = (b + 2 * ↑j) + (-2 * ↑j) by ring]
  rw [HahnSeries.coeff_single_mul_add]
  simp

lemma neg_A_pow_mul_Q₀_pow_eq_single (j ℓ : ℕ) :
    (-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) =
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  simp only [A_hahn, Q₀, ← HahnSeries.single_neg]
  rw [HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp [mul_comm, mul_left_comm]

lemma pointwise_telescope (j ℓ : ℕ) :
    (-A_hahn j) ^ (ℓ + 1) * Q₀ ^ ((ℓ + 1).choose 2) * V (ℓ + 1) =
    (-(A_hahn j * Q₀)) ^ (ℓ + 1) * Q₀ ^ ((ℓ + 1).choose 2) * V (ℓ + 1) -
    A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ) := by
  rw [neg_A_Q₀_pow j (ℓ + 1), neg_A_Q₀_pow j ℓ,
    show (ℓ + 1).choose 2 = ℓ.choose 2 + ℓ from by simp [Nat.choose_succ_succ, add_comm],
    pow_add, V_recurrence ℓ]
  ring

lemma V_coeff_neg_eq_zero (ℓ : ℕ) (d : ℤ) (hd : d < 0) :
    (V ℓ).coeff d = 0 := by
  simp only [V, ι_hahn, HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range (by simp_all)

lemma expr_ge_ell_of_large (j ℓ : ℕ) (hℓ : 2 * j + 2 ≤ ℓ) :
    (ℓ : ℤ) ≤ -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) := by
  have hge : 1 ≤ ℓ := by omega
  have hdvd : 2 ∣ ℓ * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk] <;> ring_nf <;> omega
  have h₂ : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
    have := Nat.choose_two_right ℓ
    omega
  zify [hge] at h₂
  nlinarith

lemma finite_exponent_le (j : ℕ) (b : ℤ) :
    {ℓ : ℕ | -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) ≤ b}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ℓ : ℕ, N ≤ ℓ → b < -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) :=
    ⟨(b.toNat + 1) + (2 * j + 2), fun ℓ hℓ =>
      lt_of_lt_of_le (by omega) (expr_ge_ell_of_large j ℓ (by omega))⟩
  exact (Set.finite_lt_nat N).subset fun ℓ hℓ => by
    simp only [Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact not_lt.mpr hℓ (hN ℓ h)

lemma coeff_monomial_mul_V (j ℓ : ℕ) (b : ℤ) :
    ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b =
    (-1 : LaurentPolynomial ℤ) ^ ℓ * (V ℓ).coeff (b - (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2))) := by
  set e := -2 * (j : ℤ) * ↑ℓ + 2 * ↑(ℓ.choose 2)
  rw [neg_A_pow_mul_Q₀_pow_eq_single]
  conv_lhs => rw [show b = (b - e) + e by ring]
  exact HahnSeries.coeff_single_mul_add

lemma T_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b)).Finite :=
  (finite_exponent_le j b).subset fun ℓ hℓ => by
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact hℓ (by rw [coeff_monomial_mul_V, V_coeff_neg_eq_zero ℓ _ (by omega), mul_zero])

lemma neg_A_pow_mul_Q₀_pow_eq_single_general (j ℓ n : ℕ) :
    (-A_hahn j) ^ ℓ * Q₀ ^ n =
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑n : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  simp only [A_hahn, Q₀, ← HahnSeries.single_neg]
  rw [HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp [mul_comm, mul_left_comm]

lemma coeff_single_mul_general (e : ℤ) (c : LaurentPolynomial ℤ) (f : S_hahn) (b : ℤ) :
    (HahnSeries.single e c * f).coeff b = c * f.coeff (b - e) := by
  simpa using @HahnSeries.coeff_single_mul_add ℤ (LaurentPolynomial ℤ) _ _ _ _ c f (b - e) e

lemma W_term_coeff_eq (j ℓ : ℕ) (b : ℤ) :
    ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b =
    (-1 : LaurentPolynomial ℤ) ^ ℓ *
      (V ℓ).coeff (b - (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ + ℓ.choose 2))) := by
  rw [neg_A_Q₀_pow, mul_assoc ((-A_hahn j) ^ ℓ), ← pow_add,
    neg_A_pow_mul_Q₀_pow_eq_single_general, coeff_single_mul_general]

lemma W_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b)).Finite :=
  (finite_exponent_le j b).subset fun ℓ hℓ => by
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact hℓ (by rw [W_term_coeff_eq, V_coeff_neg_eq_zero ℓ _ (by
      have : (ℓ.choose 2 : ℤ) ≤ ↑(ℓ + ℓ.choose 2) := by exact_mod_cast Nat.le_add_left _ _
      linarith), mul_zero])

lemma AW_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b)).Finite :=
  (W_finite_support j (b + 2 * ↑j)).subset fun ℓ hℓ => by
    simp only [Function.mem_support] at hℓ ⊢; rwa [coeff_A_hahn_mul] at hℓ

lemma telescope_rewrite {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (N_val : ℕ)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ i ∈ Finset.range (N_val + 1), t i =
    ∑ i ∈ Finset.range (N_val + 1), w i - ∑ i ∈ Finset.range N_val, u i := by
  induction N_val with
  | zero => simp [h_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp_all [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
    abel

lemma finset_range_telescope {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (N_val : ℕ)
    (ht_van : t (N_val + 1) = 0)
    (hw_van : w (N_val + 1) = 0)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ i ∈ Finset.range (N_val + 1), t i =
    ∑ i ∈ Finset.range (N_val + 1), w i - ∑ i ∈ Finset.range (N_val + 1), u i := by
  rw [telescope_rewrite N_val h_zero h_succ]
  congr 1
  rw [Finset.sum_range_succ, show u N_val = 0 by
    have := h_succ N_val
    rw [ht_van, hw_van, zero_sub] at this
    exact neg_eq_zero.mp this.symm, add_zero]

lemma finite_support_vanishing_bound {G_type : Type*} [AddCommGroup G_type]
    {f : ℕ → G_type} (hf : (Function.support f).Finite) :
    ∃ N, ∀ i, N < i → f i = 0 :=
  (Set.exists_upper_bound_image _ id hf).imp fun _ hN i hi =>
    Function.notMem_support.mp (fun hmem => Nat.not_lt.mpr (hN i hmem) hi)

lemma exists_common_vanishing_bound {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (ht : (Function.support t).Finite)
    (hw : (Function.support w).Finite)
    (hu : (Function.support u).Finite) :
    ∃ N, ∀ i, N < i → t i = 0 ∧ w i = 0 ∧ u i = 0 :=
  (finite_support_vanishing_bound ht).elim fun Nt hNt =>
    (finite_support_vanishing_bound hw).elim fun Nw hNw =>
    (finite_support_vanishing_bound hu).elim fun Nu hNu =>
    ⟨max Nt (max Nw Nu), fun i hi =>
      ⟨hNt i (by omega), hNw i (by omega), hNu i (by omega)⟩⟩

lemma finsum_telescope {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (ht : (Function.support t).Finite)
    (hw : (Function.support w).Finite)
    (hu : (Function.support u).Finite)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ᶠ ℓ, t ℓ = ∑ᶠ ℓ, w ℓ - ∑ᶠ ℓ, u ℓ := by
  obtain ⟨N, hN⟩ := exists_common_vanishing_bound ht hw hu
  have mk_sub : ∀ (f : ℕ → G_type), (∀ i, N < i → f i = 0) →
      Function.support f ⊆ ↑(Finset.range (N + 1)) :=
    fun f hf x hx => by
      simp
      by_contra h
      exact hx (hf x (by omega))
  rw [finsum_eq_sum_of_support_subset t (mk_sub t (fun i hi => (hN i hi).1)),
      finsum_eq_sum_of_support_subset w (mk_sub w (fun i hi => (hN i hi).2.1)),
      finsum_eq_sum_of_support_subset u (mk_sub u (fun i hi => (hN i hi).2.2))]
  exact finset_range_telescope N ((hN (N + 1) (by omega)).1) ((hN (N + 1) (by omega)).2.1) h_zero h_succ

lemma E_coeff_eq_telescope (j : ℕ) (b : ℤ) :
    E_coeff (A_hahn j) b =
    ∑ᶠ ℓ : ℕ, ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b -
    ∑ᶠ ℓ : ℕ, (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b := by
  apply finsum_telescope (T_finite_support j b) (W_finite_support j b) (AW_finite_support j b)
  · simp
  · intro ℓ
    simpa only [HahnSeries.coeff_sub] using congr_arg (·.coeff b) (pointwise_telescope j ℓ)

lemma functional_equation (j : ℕ) (b : ℤ) :
    E_coeff (A_hahn j) b =
    E_coeff (A_hahn j * Q₀) b - E_coeff (A_hahn j * Q₀) (b + (2 * ↑j)) := by
  rw [E_coeff_eq_telescope]
  congr 1
  show ∑ᶠ ℓ : ℕ, (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b =
    E_coeff (A_hahn j * Q₀) (b + (2 * ↑j))
  simp_rw [coeff_A_hahn_mul]
  rfl

lemma A_hahn_succ_mul_Q₀ (j : ℕ) : A_hahn (j + 1) * Q₀ = A_hahn j := by
  simp only [A_hahn, Q₀]
  rw [HahnSeries.single_mul_single]
  exact congr_arg₂ _ (by push_cast; ring_nf) (one_mul 1)

private lemma E_coeff_A_hahn_eq_zero (j : ℕ) (b : ℤ) : E_coeff (A_hahn j) b = 0 := by
  induction j generalizing b with
  | zero => rw [functional_equation 0 b]; simp [show A_hahn 0 = 1 from by simp [A_hahn]]
  | succ j ih =>
    rw [functional_equation (j + 1) b, A_hahn_succ_mul_Q₀]
    simp [ih]

lemma exponent_identity_algebraic (j ℓ : ℕ) :
    (↑ℓ - (↑j + 1 : ℤ)) ^ 2 + ↑ℓ =
    (↑j + 1) ^ 2 + 2 * ↑(ℓ.choose 2) - 2 * ↑j * ↑ℓ := by
  rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hge
  · simp [Nat.choose_two_right]
    ring
  · have h : ℓ * (ℓ - 1) = 2 * ℓ.choose 2 := by
      have := Nat.choose_two_right ℓ
      have : 2 ∣ ℓ * (ℓ - 1) := by
        rcases Nat.even_or_odd ℓ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk] <;> ring_nf <;> omega
      omega
    zify [hge] at h
    nlinarith

lemma exponent_identity (j ℓ : ℕ) :
    ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ : ℤ) =
    (↑j + 1) ^ 2 + 2 * ↑(ℓ.choose 2) - 2 * ↑j * ↑ℓ := by
  linarith [Int.natAbs_sq (-(↑j + 1 : ℤ) + ↑ℓ), exponent_identity_algebraic j ℓ]

lemma ι_expression_eq_single_mul_V (j ℓ : ℕ) :
    let N_val := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ
    ι_hahn ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    HahnSeries.single (↑N_val : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) * V ℓ := by
  intro N_val
  rw [map_mul, map_mul, ι_neg_one_pow]
  have hq : ι_hahn (q ^ N_val) = HahnSeries.single (↑N_val : ℤ) 1 :=
    HahnSeries.ofPowerSeries_X_pow N_val
  rw [hq, HahnSeries.single_mul_single, zero_add, mul_one]
  rfl

lemma coeff_single_mul (j d : ℕ) (tail : S_hahn) :
    (HahnSeries.single ((j + 1 : ℤ) ^ 2) (1 : LaurentPolynomial ℤ) * tail).coeff (↑d) =
    tail.coeff ((d : ℤ) - (j + 1 : ℤ) ^ 2) := by
  conv_lhs => rw [show (d : ℤ) = ((d : ℤ) - (j + 1 : ℤ) ^ 2) + (j + 1 : ℤ) ^ 2 by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

lemma per_term_coeff_eq (j d ℓ : ℕ) :
    (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff
      ((d : ℤ) - ((j + 1 : ℤ)) ^ 2) := by
  set N_val := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ with hN_def
  rw [show (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    (ι_hahn ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).coeff (d : ℤ)
    from (HahnSeries.ofPowerSeries_apply_coeff _ _).symm]
  rw [ι_expression_eq_single_mul_V j ℓ]
  have hN_eq : (↑N_val : ℤ) = (↑j + 1) ^ 2 + (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2)) := by
    rw [hN_def]
    push_cast
    have h := exponent_identity j ℓ
    rw [Int.natAbs_sq] at h
    rw [sq_abs]
    linarith
  rw [show HahnSeries.single (↑N_val : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) =
    HahnSeries.single ((j + 1 : ℤ) ^ 2) (1 : LaurentPolynomial ℤ) *
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) by
      rw [HahnSeries.single_mul_single, one_mul, hN_eq]]
  rw [mul_assoc, coeff_single_mul, neg_A_pow_mul_Q₀_pow_eq_single]

lemma coeff_tsum_G_eq_zero (j d : ℕ) : letI := piTop;
    (PowerSeries.coeff d) (∑' ℓ : ℕ,
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 := by
  rw [coeff_tsum_G_eq_finsum j d, finsum_congr fun ℓ => per_term_coeff_eq j d ℓ]
  exact E_coeff_A_hahn_eq_zero j _

lemma tsum_G_eq_zero (j : ℕ) : letI := piTop;
    ∑' ℓ : ℕ, ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 :=
  PowerSeries.ext fun d => coeff_tsum_G_eq_zero j d

lemma inner_sum_neg_vanishes (j : ℕ) : letI := piTop;
    ∑' ℓ : ℕ, F (-(↑j + 1), ℓ) = 0 := by
  letI : TopologicalSpace R := piTop
  haveI : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  haveI := instIsTopologicalSemiringPiTop
  have heq : (fun ℓ : ℕ => F (-(↑j + 1), ℓ)) = (fun ℓ : ℕ =>
      PowerSeries.C (LaurentPolynomial.T (-(↑j + 1))) *
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)) := by
    ext ℓ
    simp only [F, mul_assoc]
  rw [heq, (G_summable j).tsum_mul_left, tsum_G_eq_zero j, mul_zero]

set_option maxHeartbeats 800000 in

lemma support_finset_Z_nat (d : ℕ) :
    ∃ (S_fin : Finset (ℤ × ℕ)), ∀ (z : ℤ) (ℓ : ℕ),
      (z + ↑ℓ).natAbs ^ 2 + ℓ ≤ d → (z, ℓ) ∈ S_fin := by
  use (Finset.Icc (-2 * (d : ℤ)) (d : ℤ)) ×ˢ (Finset.Icc 0 d)
  intro z ℓ h
  have h₁ : ℓ ≤ d := by nlinarith
  have h₂ : (z + ℓ).natAbs ≤ d := by nlinarith
  have h₃ : (z : ℤ) ≥ -2 * (d : ℤ) := by
    have h₅ : -(z + ↑ℓ) ≤ ↑(z + ↑ℓ).natAbs := by
      rw [← Int.natAbs_neg]
      exact Int.le_natAbs
    linarith [Int.ofNat_le.mpr h₁, Int.ofNat_le.mpr h₂]
  have h₄ : (z : ℤ) ≤ (d : ℤ) := by
    have := Int.le_natAbs (a := z + ↑ℓ)
    nlinarith [Int.ofNat_le.mpr h₂]
  simp_all

lemma coeff_F_vanishes (z : ℤ) (ℓ : ℕ) (d : ℕ) (h : d < (z + ↑ℓ).natAbs ^ 2 + ℓ) :
    (PowerSeries.coeff d) (F (z, ℓ)) = 0 :=
  PowerSeries.coeff_of_lt_order _ (Nat.cast_lt.mpr h |>.trans_le (order_F_ge z ℓ))

lemma coeff_F_summable (d : ℕ) : letI := piTop;
    Summable (fun (p : ℤ × ℕ) => (PowerSeries.coeff d) (F p)) := by
  letI := piTop; obtain ⟨S_fin, hS⟩ := support_finset_Z_nat d
  exact summable_of_ne_finset_zero (s := S_fin) fun ⟨z, ℓ⟩ hzl =>
    coeff_F_vanishes z ℓ d (by contrapose! hzl; exact hS z ℓ hzl)

lemma tsum_F_nonneg_eq_tsum_G : letI := piTop;
    (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) =
    (∑' (p : ℕ × ℕ), G p) := by
  letI := piTop
  have : (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) =
         (∑' (p : ℕ × ℕ), F ((↑p.1 : ℤ), p.2)) := by
    let e : ℕ × ℕ ≃ {p : ℤ × ℕ // 0 ≤ p.1} :=
      { toFun := fun p => ⟨(↑p.1, p.2), Int.natCast_nonneg p.1⟩
        invFun := fun p => (p.1.1.toNat, p.1.2)
        left_inv := fun p => by simp [Int.toNat_natCast]
        right_inv := fun ⟨⟨z, n⟩, hz⟩ => by
          simp only
          exact Subtype.ext (Prod.ext (by simp [Int.toNat_of_nonneg hz]) rfl) }
    rw [← Equiv.tsum_eq e]; congr 1
  rw [this]
  exact tsum_congr fun ⟨k, ℓ⟩ => by simp only [F, G, show (↑k + ↑ℓ : ℤ).natAbs = k + ℓ by omega]

lemma coeff_F_neg_finite_support (d : ℕ) :
    ∃ (S_fin : Finset (ℕ × ℕ)), ∀ p : ℕ × ℕ, p ∉ S_fin →
      (PowerSeries.coeff d) (F (-(↑p.1 + 1), p.2)) = 0 := by
  obtain ⟨S_fin, hS⟩ := (finite_neg_support_set d).exists_finset
  exact ⟨S_fin, fun p hp ↦ coeff_F_vanishes _ _ d (by
    simp only [hS, Set.mem_ofPred_eq] at hp
    omega)⟩

lemma summable_F_neg_reindexed : letI := piTop;
    Summable (fun p : ℕ × ℕ => F (-(↑p.1 + 1), p.2)) := by
  letI := piTop; rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  exact (coeff_F_neg_finite_support d).elim fun S_fin hS =>
    summable_of_ne_finset_zero (s := S_fin) fun p hp => hS p hp

lemma tsum_F_neg_NxN_eq_zero : letI := piTop;
    (∑' (c : ℕ × ℕ), F (-(↑c.1 + 1), c.2)) = 0 := by
  letI := piTop
  haveI := instIsTopologicalSemiringPiTop
  haveI := piTop_T3
  rw [show (fun c : ℕ × ℕ => F (-(↑c.1 + 1), c.2)) = fun c =>
      F (-(↑c.1 + 1 : ℤ), c.2) from rfl,
    @Summable.tsum_prod' R ℕ ℕ _ piTop _ _ _ summable_F_neg_reindexed inner_sum_summable]
  simp only [inner_sum_neg_vanishes, tsum_zero]

lemma tsum_F_neg_eq_zero : letI := piTop;
    (∑' (p : {p : ℤ × ℕ // ¬(0 ≤ p.1)}), F p.val) = 0 := by
  letI := piTop
  rw [← Equiv.tsum_eq negReindex]
  simp only [negReindex, Equiv.coe_fn_mk]
  exact tsum_F_neg_NxN_eq_zero

lemma tsum_F_split : letI := piTop;
    (∑' (p : ℤ × ℕ), F p) =
    (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) +
    (∑' (p : {p : ℤ × ℕ // ¬(0 ≤ p.1)}), F p.val) := by
  letI : UniformSpace R := piUnif
  haveI : IsUniformAddGroup R := PowerSeries.WithPiTopology.instIsUniformAddGroup _
  haveI : CompleteSpace R := PowerSeries.WithPiTopology.instCompleteSpace _
  haveI : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have hsumm : Summable (fun p : ℤ × ℕ ↦ F p) := by
    rw [show piUnif.toTopologicalSpace = piTop from rfl,
      PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    exact coeff_F_summable
  exact (hsumm.tsum_subtype_add_tsum_subtype_compl {p | 0 ≤ p.1}).symm

theorem tsum_F_eq_tsum_G : letI := piTop;
    (∑' p : ℤ × ℕ, F p) = (∑' p : ℕ × ℕ, G p) := by
  letI := piTop
  rw [tsum_F_split, tsum_F_nonneg_eq_tsum_G, tsum_F_neg_eq_zero]
  ring

lemma restrict_Z_to_N : letI := piTop;
    (∑' p : ℤ × ℕ, PowerSeries.C (LaurentPolynomial.T p.1) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    (∑' p : ℕ × ℕ, PowerSeries.C (LaurentPolynomial.T (↑p.1)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := tsum_F_eq_tsum_G

lemma double_sum_factors : letI := piTop;
    (∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    rhs * (∑' ℓ : ℕ, (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  letI := piTop
  rw [rhs_product_eq_double_sum_over_Z, reindex_Z_sum, restrict_Z_to_N]

lemma triple_product_eq_rhs : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) *
    qPochhammerInf (-q * aI) (q ^ 2) = rhs := by
  letI := piTop
  rw [double_sum_expansion, double_sum_factors, mul_assoc]
  conv_lhs => rw [show -q * aI = -(q * aI) by ring]
  rw [euler_inverse (q * aI) constantCoeff_q_mul_aI, mul_one]

lemma multipliable_P3_factors : letI := piTop;
    Multipliable (fun n : ℕ => 1 - (-q * aI) * (q ^ 2) ^ n : ℕ → R) := by
  letI := piTop
  have key : Filter.Tendsto (fun n => (-((-q * aI) * (q ^ 2) ^ n)).order) Filter.atTop (nhds ⊤) := by
    simp only [PowerSeries.order_neg]
    exact order_neg_q_aI_tendsto_top
  convert PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    (R := LaurentPolynomial ℤ) key using 1
  all_goals first | (funext n; exact sub_eq_add_neg _ _) | (ext n; rfl)

lemma constantCoeff_P3 : letI := piTop;
    (qPochhammerInf (-q * aI) (q ^ 2) : R).constantCoeff = 1 := by
  letI := piTop
  haveI : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  unfold qPochhammerInf
  rw [tprod_eq_of_multipliable_unconditional multipliable_P3_factors]
  have := multipliable_P3_factors.map_tprod
    (PowerSeries.constantCoeff (R := LaurentPolynomial ℤ)).toMonoidHom
    (PowerSeries.WithPiTopology.continuous_constantCoeff _)
  simp only [MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at this
  rw [this]
  simp only [map_sub, map_one, map_mul, map_neg, map_pow,
    PowerSeries.constantCoeff_X, neg_zero, zero_mul, sub_zero]
  exact tprod_one

lemma double_sum_eq_rhs_mul_inv : letI := piTop;
    (∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    rhs * PowerSeries.invOfUnit (qPochhammerInf (-q * aI) (q ^ 2)) 1 := by
  letI := piTop; rw [← double_sum_expansion]
  calc qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2)
      = _ * qPochhammerInf (-q * aI) (q ^ 2) *
          PowerSeries.invOfUnit (qPochhammerInf (-q * aI) (q ^ 2)) 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit _ _ constantCoeff_P3, mul_one]
    _ = _ := by rw [triple_product_eq_rhs]

theorem jacobi_triple_product : lhs = rhs := by
  unfold lhs
  rw [double_sum_expansion, double_sum_eq_rhs_mul_inv, mul_assoc,
      PowerSeries.invOfUnit_mul _ _ (by rw [constantCoeff_P3]; rfl), mul_one]


/-! A corrected 2-dissection of the A000521 Euler denominator modulo 32. -/

namespace A000521GaussFromJTP
open PowerSeries Finset A000521Mod32Denominator

noncomputable def evalNegOne : LaurentPolynomial ℤ →+* ZMod 32 :=
  LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 32)) (-1 : (ZMod 32)ˣ)

private theorem eval_pos (k : ℕ) :
    evalNegOne (LaurentPolynomial.T (k : ℤ)) = (-1 : ZMod 32)^k := by
  rw [evalNegOne, LaurentPolynomial.eval₂_T_n]
  simp

private theorem eval_neg (k : ℕ) :
    evalNegOne (LaurentPolynomial.T (-(k : ℤ))) = (-1 : ZMod 32)^k := by
  rw [evalNegOne, LaurentPolynomial.eval₂_T_neg_n]
  have h : ((-1 : (ZMod 32)ˣ)⁻¹ : (ZMod 32)ˣ) = -1 := by decide
  rw [h]
  simp

private noncomputable def specialization : R →+* R32 := PowerSeries.map evalNegOne

private theorem specialization_a : specialization a = -1 := by
  unfold specialization
  rw [map_C]
  simpa using congrArg (C (R := ZMod 32)) (eval_pos 1)

private theorem specialization_aI : specialization aI = -1 := by
  unfold specialization
  rw [map_C]
  simpa using congrArg (C (R := ZMod 32)) (eval_neg 1)

private theorem specialization_q : specialization q = X := map_X _

private noncomputable def supportDegree (d : ℕ) : Finset ℤ :=
  if d = 0 then {0}
  else if d.sqrt^2=d then {(d.sqrt : ℤ), -(d.sqrt : ℤ)} else ∅

private theorem mem_supportDegree (m : ℤ) (d : ℕ) :
    m ∈ supportDegree d ↔ m.natAbs^2=d := by
  classical
  by_cases hd : d=0
  · subst d
    simp [supportDegree, Int.natAbs_eq_zero]
  · by_cases hs : d.sqrt^2=d
    · rw [supportDegree, if_neg hd, if_pos hs]
      constructor
      · intro hm
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with hm | hm <;> simp [hm, hs]
      · intro hm
        have h : d.sqrt=m.natAbs := by rw [←hm, Nat.sqrt_eq']
        have hh := Int.natAbs_eq m
        rw [←h] at hh
        simpa only [mem_insert,mem_singleton] using hh
    · rw [supportDegree, if_neg hd, if_neg hs]
      simp only [notMem_empty, false_iff]
      intro hm
      apply hs
      rw [← hm, Nat.sqrt_eq']

private theorem coeff_specialization_rhs (d : ℕ) :
    coeff d (specialization rhs) = coeff d theta4 := by
  classical
  letI := piTop
  change evalNegOne (coeff d rhs) = _
  rw [rhs, summable_rhs_terms.map_tsum (coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff _ d)]
  simp_rw [show q = (X : R) from rfl, coeff_C_mul_X_pow]
  rw [tsum_eq_sum (s := supportDegree d) (fun m hm => if_neg (fun h => hm ((mem_supportDegree m d).mpr (by omega)))),
    map_sum, theta4, coeff_mk]
  by_cases hd : d=0
  · subst d
    simp [supportDegree]
  · by_cases hs : d.sqrt^2=d
    · have hp : 0 < d.sqrt := by
        by_contra hn
        have hz : d.sqrt=0 := by omega
        simp [hz] at hs
        exact hd hs.symm
      have hne : (d.sqrt : ℤ) ≠ -(d.sqrt : ℤ) := by omega
      rw [if_neg hd, if_pos hs, supportDegree, if_neg hd, if_pos hs,
        sum_insert (by simpa only [mem_singleton] using hne), sum_singleton]
      simp only [Int.natAbs_natCast, Int.natAbs_neg, hs, if_true, eval_pos, eval_neg]
      ring
    · simp [supportDegree, hd, hs]

theorem specialization_rhs : specialization rhs = theta4 := by
  ext d
  exact coeff_specialization_rhs d

end A000521GaussFromJTP

namespace A000521GaussFromJTP
open PowerSeries Finset A000521Mod32Denominator

attribute [local instance] piTop

noncomputable def truncOdd (N : ℕ) : R32 :=
  ∏ i ∈ range N, (1 - (X : R32)^(2*i+1))

noncomputable def fullOdd : R32 := PowerSeries.mk fun n => coeff n (truncOdd n)

private theorem truncOdd_step (N n : ℕ) (hn : n ≤ N) :
    coeff n (truncOdd (N+1)) = coeff n (truncOdd N) := by
  simp only [truncOdd, prod_range_succ, mul_sub, mul_one, map_sub]
  rw [mul_comm _ ((X : R32)^(2*N+1)), coeff_X_pow_mul', if_neg (by omega), sub_zero]

private theorem truncOdd_coeff (N n : ℕ) (h : n ≤ N) :
    coeff n (truncOdd N) = coeff n fullOdd := by
  obtain ⟨k,rfl⟩ : ∃ k, N=n+k := ⟨N-n,by omega⟩
  clear h
  induction k with
  | zero => simp [fullOdd]
  | succ k ih => rw [Nat.add_succ, truncOdd_step _ n (by omega), ih]

private theorem split_trunc (N : ℕ) :
    A000521Mod32Denominator.trunc 1 1 (2*N) = A000521Mod32Denominator.trunc 2 1 N * truncOdd N := by
  induction N with
  | zero => simp [A000521Mod32Denominator.trunc, truncOdd]
  | succ N ih =>
    simp only [A000521Mod32Denominator.trunc, truncOdd, pow_one, mul_one] at ih ⊢
    rw [show 2*(N+1)=(2*N+1)+1 by omega, prod_range_succ _ (2*N+1), prod_range_succ _ (2*N), ih]
    simp only [prod_range_succ _ N]
    rw [show (N+1)*2 = (2*N+1)+1 by omega]
    ring

private theorem split_full : full 1 1 = full 2 1 * fullOdd := by
  ext n
  rw [← coeff_trunc_eq_full 1 1 (2*n) n (by decide) (by omega), split_trunc, coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_trunc_eq_full 2 1 n p.1 (by decide) (by omega),
    truncOdd_coeff n p.2 (by omega)]

private theorem map_qPoch (A Q : R) (N : ℕ) :
    specialization (qPoch A Q N) = qPoch (specialization A) (specialization Q) N := by
  simp only [qPoch, map_prod, map_sub, map_one, map_mul, map_pow]

private theorem coeff_specialization_factor (x : R) (d : ℕ) :
    coeff d (specialization (qPochhammerInf (-x*q) (q^2))) =
      coeff d (qPoch (specialization (-x*q)) ((X : R32)^2) (d+1)) := by
  have hQ : specialization (q^2) = (X : R32)^2 := by rw [map_pow, specialization_q]
  rw [← hQ, ← map_qPoch]
  exact congrArg evalNegOne (lhs_coeff_stable x d (d+1) (by omega))

private theorem qPoch_even32 (N : ℕ) :
    qPoch ((X : R32)^2) ((X : R32)^2) N = A000521Mod32Denominator.trunc 2 1 N := by
  unfold qPoch A000521Mod32Denominator.trunc
  apply prod_congr rfl
  intro i _
  rw [pow_one, ← pow_succ', ← pow_mul, Nat.mul_comm]

private theorem qPoch_odd32 (N : ℕ) :
    qPoch (X : R32) ((X : R32)^2) N = truncOdd N := by
  unfold qPoch truncOdd
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_succ']

private theorem specialization_even : specialization (qPochhammerInf (q^2) (q^2)) = full 2 1 := by
  ext d
  have h := coeff_specialization_factor (-q) d
  simp only [neg_neg, ← pow_two, map_pow, specialization_q, qPoch_even32] at h
  rw [h, coeff_trunc_eq_full 2 1 (d+1) d (by decide) (by omega)]

private theorem specialization_odd (x : R) (hx : specialization x = -1) :
    specialization (qPochhammerInf (-x*q) (q^2)) = fullOdd := by
  ext d
  rw [coeff_specialization_factor, map_mul, map_neg, hx, neg_neg, one_mul,
    specialization_q, qPoch_odd32, truncOdd_coeff _ _ (by omega)]

theorem specialization_lhs : specialization lhs = full 2 1 * fullOdd^2 := by
  unfold lhs
  rw [show -q*a = -a*q by ring, show -q*aI = -aI*q by ring]
  rw [map_mul, map_mul, specialization_even, specialization_odd a specialization_a,
    specialization_odd aI specialization_aI]
  ring

theorem gaussMod32 : GaussMod32 := by
  have h := congrArg specialization jacobi_triple_product
  rw [specialization_lhs, specialization_rhs] at h
  unfold GaussMod32
  rw [← full_expand_two]
  calc
    _ = (full 2 1 * fullOdd)^2 := by rw [← split_full]
    _ = full 2 1 * (full 2 1 * fullOdd^2) := by ring
    _ = _ := by rw [h]

end A000521GaussFromJTP

namespace A000521DiagonalSupport
open PowerSeries Finset

/-- A nonzero coefficient at a negative Laurent index m has q-degree at least m². -/
def ParabolaSupported (F : R) : Prop :=
  ∀ (j : ℕ) (m : ℤ), (coeff j F).coeff m ≠ 0 → m < 0 → m^2 ≤ (j : ℤ)

def MinLaurentBound (i : ℕ) (F : R) : Prop :=
  ∀ (j : ℕ) (m : ℤ), (coeff j F).coeff m ≠ 0 → -(i : ℤ) ≤ m

noncomputable def term (m : ℤ) (k : ℕ) : R :=
  C (LaurentPolynomial.T m) * (X : R)^k

theorem degree_le_three_mul_add_one {d j : ℕ} {m : ℤ}
    (hm : m < 0 → m^2 ≤ (j : ℤ)) (hd : (j : ℤ) + m = 2*(d : ℤ)) :
    j ≤ 3*d+1 := by
  by_cases h : m ≤ -2
  · have hs := hm (by omega)
    have hprod := mul_nonneg (show 0 ≤ -m-2 by omega) (show 0 ≤ -m-1 by omega)
    have hm' : -(d : ℤ)-1 ≤ m := by nlinarith
    omega
  · omega

theorem degree_le_four_mul_add_one {d j : ℕ} {m : ℤ}
    (hm : m < 0 → m^2 ≤ (j : ℤ)) (hd : (j : ℤ) + m = 2*(d : ℤ)) :
    j ≤ 4*d+1 := by
  have h := degree_le_three_mul_add_one hm hd
  omega

private theorem coeff_one_indices (j : ℕ) (m : ℤ) (h : (coeff j (1 : R)).coeff m ≠ 0) :
    j=0 ∧ m=0 := by
  rw [coeff_one] at h
  by_cases hj : j=0
  · subst j
    rw [if_pos rfl, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at h
    exact ⟨rfl, by by_contra hm; exact h (if_neg (Ne.symm hm))⟩
  · exfalso
    exact h (by simp [hj])

theorem one_parabola : ParabolaSupported (1 : R) := by
  intro j m h hm
  have h0 := (coeff_one_indices j m h).2
  omega

private theorem one_minLaurent : MinLaurentBound 0 (1 : R) := by
  intro j m h
  simp [(coeff_one_indices j m h).2]

private theorem add_parabola {F G : R} (hF : ParabolaSupported F) (hG : ParabolaSupported G) :
    ParabolaSupported (F+G) := by
  intro j m hn hm
  change (coeff j (F + G)).coeff m ≠ 0 at hn
  rw [map_add, AddMonoidAlgebra.coeff_add] at hn
  change (coeff j F).coeff m + (coeff j G).coeff m ≠ 0 at hn
  by_cases h : (coeff j F).coeff m = 0
  · rw [h, zero_add] at hn
    exact hG j m hn hm
  · exact hF j m h hm

private theorem neg_parabola {F : R} (hF : ParabolaSupported F) : ParabolaSupported (-F) := by
  intro j m hn hm
  rw [map_neg, AddMonoidAlgebra.coeff_neg] at hn
  change -((coeff j F).coeff m) ≠ 0 at hn
  rw [neg_ne_zero] at hn
  exact hF j m hn hm

private theorem coeff_term_mul (F : R) (k j : ℕ) (m u : ℤ) :
    (coeff j (term m k * F)).coeff u =
      if k ≤ j then (coeff (j-k) F).coeff (u-m) else 0 := by
  rw [term, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hj : k ≤ j
  · rw [if_pos hj, if_pos hj, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    rw [sub_eq_add_neg, add_comm]
  · simp [hj]

theorem mul_nonneg_term_parabola {F : R} (hF : ParabolaSupported F)
    {m : ℤ} (hm : 0 ≤ m) (k : ℕ) : ParabolaSupported (term m k * F) := by
  intro j u hu hneg
  rw [coeff_term_mul] at hu
  by_cases h : k ≤ j
  · rw [if_pos h] at hu
    have hh := hF (j-k) (u-m) hu (by omega)
    have hcast : ((j-k : ℕ) : ℤ) ≤ j := by omega
    have hprod := mul_nonneg hm (show 0 ≤ m-2*u by omega)
    nlinarith
  · exact False.elim (hu (if_neg h))

private theorem step_neg_factor {i : ℕ} {F : R}
    (hF : ParabolaSupported F) (hmin : MinLaurentBound i F) :
    ParabolaSupported (F*(1+term (-1) (2*i+1))) ∧
    MinLaurentBound (i+1) (F*(1+term (-1) (2*i+1))) := by
  rw [mul_add,mul_one,mul_comm F (term _ _)]
  refine ⟨add_parabola hF ?_,?_⟩
  · intro j m h hm
    rw [coeff_term_mul] at h
    by_cases hj : 2*i+1 ≤ j
    · rw [if_pos hj] at h
      have hb := hmin (j-(2*i+1)) (m-(-1)) h
      have hcast : ((j-(2*i+1) : ℕ) : ℤ) = (j : ℤ)-(2*(i : ℤ)+1) := by omega
      by_cases hm' : m-(-1) < 0
      · have hh := hF (j-(2*i+1)) (m-(-1)) h hm'
        rw [hcast] at hh
        nlinarith
      · have he : m = -1 := by omega
        rw [he]
        norm_num
        omega
    · exact False.elim (h (if_neg hj))
  · intro j m h
    rw [map_add, AddMonoidAlgebra.coeff_add] at h
    change (coeff j F).coeff m + (coeff j (term (-1) (2*i+1)*F)).coeff m ≠ 0 at h
    by_cases h0 : (coeff j F).coeff m = 0
    · rw [h0, zero_add, coeff_term_mul] at h
      by_cases hj : 2*i+1 ≤ j
      · rw [if_pos hj] at h
        have hb := hmin (j-(2*i+1)) (m-(-1)) h
        omega
      · exact False.elim (h (if_neg hj))
    · have h0' := hmin j m h0
      omega

theorem negative_factors_parabola (N : ℕ) :
    ParabolaSupported (∏ i ∈ range N, (1+term (-1) (2*i+1))) ∧
    MinLaurentBound N (∏ i ∈ range N, (1+term (-1) (2*i+1))) := by
  induction N with
  | zero => simpa only [range_zero,prod_empty] using And.intro one_parabola one_minLaurent
  | succ N ih =>
    rw [prod_range_succ]
    exact step_neg_factor ih.1 ih.2

private theorem mul_positive_factors {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    ParabolaSupported ((∏ i ∈ range N, (1+term 1 (2*i+1))) * F) := by
  induction N with
  | zero => simpa only [range_zero,prod_empty,one_mul] using hF
  | succ N ih =>
    rw [prod_range_succ, mul_comm _ (1+term _ _), mul_assoc, add_mul,one_mul]
    exact add_parabola ih (mul_nonneg_term_parabola ih (by decide) _)

private theorem mul_even_factors {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    ParabolaSupported ((∏ i ∈ range N, (1-term 0 (2*i+2))) * F) := by
  induction N with
  | zero => simpa only [range_zero,prod_empty,one_mul] using hF
  | succ N ih =>
    rw [prod_range_succ, mul_comm _ (1-term _ _), mul_assoc, sub_mul,one_mul,sub_eq_add_neg]
    exact add_parabola ih (neg_parabola (mul_nonneg_term_parabola ih (by decide) _))

end A000521DiagonalSupport

namespace A000521DiagonalSupport
open PowerSeries Finset
attribute [local instance] piTop

noncomputable def finiteJTP (N : ℕ) : R :=
  qPoch (q^2) (q^2) N * qPoch (-q*a) (q^2) N * qPoch (-q*aI) (q^2) N

theorem finiteJTP_parabola (N : ℕ) : ParabolaSupported (finiteJTP N) := by
  have he : qPoch (q^2) (q^2) N = ∏ i ∈ range N, (1-term 0 (2*i+2)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    simp only [term, LaurentPolynomial.T_zero, map_one, one_mul]
    change 1-(X : R)^2*((X : R)^2)^i = 1-X^(2*i+2)
    rw [←pow_mul, ←pow_add, add_comm 2 (2*i)]
  have hp : qPoch (-q*a) (q^2) N = ∏ i ∈ range N, (1+term 1 (2*i+1)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    change 1 - (-(X : R) * C (LaurentPolynomial.T 1)) * (X^2)^i =
      1 + C (LaurentPolynomial.T 1) * X^(2*i+1)
    rw [← pow_mul, pow_succ]
    ring
  have hn : qPoch (-q*aI) (q^2) N = ∏ i ∈ range N, (1+term (-1) (2*i+1)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    change 1 - (-(X : R) * C (LaurentPolynomial.T (-1))) * (X^2)^i =
      1 + C (LaurentPolynomial.T (-1)) * X^(2*i+1)
    rw [← pow_mul, pow_succ]
    ring
  rw [finiteJTP, he, hp, hn, mul_assoc]
  exact mul_even_factors (mul_positive_factors (negative_factors_parabola N).1 N) N

private theorem agrees_mul {F F' G G' : R} {n : ℕ}
    (hF : ∀ i ≤ n, coeff i F = coeff i F')
    (hG : ∀ i ≤ n, coeff i G = coeff i G') :
    ∀ i ≤ n, coeff i (F*G) = coeff i (F'*G') := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hF _ (by omega), hG _ (by omega)]

theorem coeff_lhs_eq_finiteJTP {j N : ℕ} (hj : j < N) :
    coeff j lhs = coeff j (finiteJTP N) := by
  unfold lhs finiteJTP
  apply agrees_mul (n := j) (agrees_mul (n := j) ?_ ?_) ?_ j le_rfl
  · intro i hi
    have h := lhs_coeff_stable (-q) i N (by omega)
    simp only [neg_neg, ←pow_two] at h
    exact h
  · intro i hi
    rw [show -q*a = -a*q by ring]
    exact lhs_coeff_stable a i N (by omega)
  · intro i hi
    rw [show -q*aI = -aI*q by ring]
    exact lhs_coeff_stable aI i N (by omega)

theorem lhs_parabola : ParabolaSupported lhs := by
  intro j m h hm
  rw [coeff_lhs_eq_finiteJTP (N := j+1) (by omega)] at h
  exact finiteJTP_parabola (j+1) j m h hm

theorem rhs_parabola : ParabolaSupported rhs := by
  rw [← jacobi_triple_product]
  exact lhs_parabola

/-- Only indices at most 3d+1 contribute to diagonal degree d. -/
theorem diagonal_tail_zero {F : R} (h : ParabolaSupported F) {d j : ℕ} (hj : 3*d+1 < j) :
    (coeff j F).coeff (2*(d : ℤ)-(j : ℤ)) = 0 := by
  by_contra hn
  have hb := degree_le_three_mul_add_one (h j _ hn) (by omega : (j : ℤ)+(2*(d : ℤ)-(j : ℤ))=2*(d : ℤ))
  omega

noncomputable def diagEval (F : R) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ j ∈ range (3*d+2), (coeff j F).coeff (2*(d : ℤ)-(j : ℤ))

theorem diagEval_rhs_eq_lhs : diagEval rhs = diagEval lhs :=
  congrArg diagEval jacobi_triple_product.symm

end A000521DiagonalSupport

namespace A000521DiagonalSupport
open PowerSeries Finset

private theorem nonneg_weight {F : R} (hF : ParabolaSupported F) {j : ℕ} {m : ℤ}
    (h : (coeff j F).coeff m ≠ 0) : 0 ≤ (j : ℤ)+m := by
  by_cases hm : m < 0
  · have hs := hF j m h hm
    have hh := mul_nonneg (show 0 ≤ -m by omega) (show 0 ≤ -m-1 by omega)
    nlinarith
  · omega

theorem coeff_diagEval_of_cutoff {F : R} (hF : ParabolaSupported F) {d N : ℕ}
    (hN : 3*d+2 ≤ N) :
    coeff d (diagEval F) = ∑ j ∈ range N, (coeff j F).coeff (2*(d : ℤ)-(j : ℤ)) := by
  rw [diagEval, coeff_mk]
  apply sum_subset (range_mono hN)
  intro j _ hj
  apply diagonal_tail_zero hF
  rw [mem_range] at hj
  omega

theorem diagEval_add (F G : R) : diagEval (F+G) = diagEval F + diagEval G := by
  ext d
  simp only [diagEval, coeff_mk, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    sum_add_distrib]

theorem diagEval_neg (F : R) : diagEval (-F) = -diagEval F := by
  ext d
  simp only [diagEval, coeff_mk, map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    sum_neg_distrib]

/-- A single even-weight monomial shifts the diagonal. The product support
    hypothesis is essential; parabolic support is not closed under arbitrary products. -/
theorem diagEval_term_mul {F : R} (hF : ParabolaSupported F) {m : ℤ} {k e : ℕ}
    (hew : (k : ℤ)+m = 2*(e : ℤ))
    (hP : ParabolaSupported (term m k*F)) :
    diagEval (term m k*F) = (X : PowerSeries ℤ)^e * diagEval F := by
  ext d
  rw [coeff_X_pow_mul']
  by_cases hd : e ≤ d
  · rw [if_pos hd, coeff_diagEval_of_cutoff hP
      (show 3*d+2 ≤ k+max (3*d+2) (3*(d-e)+2) by omega)]
    rw [sum_range_add]
    have hz : (∑ j ∈ range k, (coeff j (term m k*F)).coeff
      (2*(d : ℤ)-(j : ℤ))) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [coeff_term_mul, if_neg (by have := mem_range.mp hj; omega)]
    rw [hz, zero_add, coeff_diagEval_of_cutoff hF (le_max_right _ _)]
    apply sum_congr rfl
    intro j _
    rw [coeff_term_mul, if_pos (by omega), show k+j-k=j by omega]
    congr 1
    omega
  · rw [if_neg hd, diagEval, coeff_mk]
    apply sum_eq_zero
    intro j _
    rw [coeff_term_mul]
    by_cases hj : k ≤ j
    · rw [if_pos hj]
      by_contra hn
      have hh := nonneg_weight hF hn
      omega
    · rw [if_neg hj]

private theorem neg_factor_shift_support {F : R} {i : ℕ} (hF : ParabolaSupported F)
    (hi : MinLaurentBound i F) : ParabolaSupported (term (-1) (2*i+1)*F) := by
  have H := add_parabola (step_neg_factor hF hi).1 (neg_parabola hF)
  have he : F*(1+term (-1) (2*i+1)) + -F = term (-1) (2*i+1)*F := by ring
  rwa [he] at H

theorem diagEval_negative_factor {F : R} {i : ℕ} (hF : ParabolaSupported F)
    (hi : MinLaurentBound i F) :
    diagEval (F*(1+term (-1) (2*i+1))) =
      (1+(X : PowerSeries ℤ)^i)*diagEval F := by
  rw [mul_add,mul_one,mul_comm F (term _ _),diagEval_add,
    diagEval_term_mul hF (show ((2*i+1 : ℕ) : ℤ)+(-1) = 2*(i : ℤ) by omega)
      (neg_factor_shift_support hF hi),add_mul,one_mul]

theorem diagEval_positive_factor {F : R} (hF : ParabolaSupported F) (i : ℕ) :
    diagEval ((1+term 1 (2*i+1))*F) =
      (1+(X : PowerSeries ℤ)^(i+1))*diagEval F := by
  rw [add_mul,one_mul,diagEval_add,
    diagEval_term_mul hF (show ((2*i+1 : ℕ) : ℤ)+1 = 2*((i+1 : ℕ) : ℤ) by omega)
      (mul_nonneg_term_parabola hF (by decide) _),add_mul,one_mul]

theorem diagEval_even_factor {F : R} (hF : ParabolaSupported F) (i : ℕ) :
    diagEval ((1-term 0 (2*i+2))*F) =
      (1-(X : PowerSeries ℤ)^(i+1))*diagEval F := by
  rw [sub_mul,one_mul,sub_eq_add_neg,diagEval_add,diagEval_neg,
    diagEval_term_mul hF (show ((2*i+2 : ℕ) : ℤ)+0 = 2*((i+1 : ℕ) : ℤ) by omega)
      (mul_nonneg_term_parabola hF (by decide) _), ← sub_eq_add_neg,sub_mul,one_mul]

/-- The extra product-support hypothesis cannot be omitted, even for one monomial
    whose total weight is even. -/
theorem even_parabola_not_mul :
    ∃ F : R, ParabolaSupported F ∧
      (∀ j m, (coeff j F).coeff m ≠ 0 → Even ((j : ℤ)+m)) ∧
      diagEval (F*F) ≠ diagEval F * diagEval F := by
  let F := term (-1) 1
  have hc : ∀ j m, (coeff j F).coeff m ≠ 0 → (j=1 ∧ m= -1) := by
    intro j m h
    change (coeff j (C (LaurentPolynomial.T (-1))*(X : R)^1)).coeff m ≠ 0 at h
    rw [coeff_C_mul_X_pow] at h
    split_ifs at h with hj
    · rw [LaurentPolynomial.T_apply] at h
      split_ifs at h with hm
      · exact ⟨by omega,hm.symm⟩
      · exact False.elim (h rfl)
    · exact False.elim (h rfl)
  have hF0 : coeff 0 (diagEval F) = 1 := by
    rw [diagEval, coeff_mk]
    simp [F, term, Finset.sum_range_succ]
  have hFF : F*F = term (-2) 2 := by
    dsimp [F,term]
    calc
      _ = (C (LaurentPolynomial.T (-1))*C (LaurentPolynomial.T (-1)))*(X : R)^2 := by ring
      _ = _ := by rw [← map_mul, ← LaurentPolynomial.T_add]; rfl
  have hFF0 : coeff 0 (diagEval (F*F)) = 0 := by
    rw [hFF,diagEval,coeff_mk]
    simp [term, Finset.sum_range_succ]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro j m h _
    obtain ⟨rfl,rfl⟩ := hc j m h
    decide
  · intro j m h
    obtain ⟨rfl,rfl⟩ := hc j m h
    exact ⟨0,by decide⟩
  · intro h
    have he := congrArg (coeff 0) h
    rw [hFF0, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hF0] at he
    norm_num at he

end A000521DiagonalSupport

namespace A000521DiagonalSupport
open PowerSeries Finset

private theorem diagEval_one : diagEval (1 : R) = 1 := by
  ext d
  rw [coeff_one,diagEval,coeff_mk]
  by_cases hd : d=0
  · subst d
    simp [Finset.sum_range_succ, coeff_one, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  · rw [if_neg hd]
    apply sum_eq_zero
    intro j _
    by_contra hn
    obtain ⟨hj,hm⟩ := coeff_one_indices j _ hn
    omega

theorem diagEval_negative_product (N : ℕ) :
    diagEval (∏ i ∈ range N, (1+term (-1) (2*i+1))) =
      ∏ i ∈ range N, (1+(X : PowerSeries ℤ)^i) := by
  induction N with
  | zero => simpa only [range_zero,prod_empty] using diagEval_one
  | succ N ih =>
    rw [prod_range_succ,diagEval_negative_factor (negative_factors_parabola N).1
      (negative_factors_parabola N).2, ih, prod_range_succ]
    exact mul_comm _ _

theorem diagEval_positive_product {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    diagEval ((∏ i ∈ range N, (1+term 1 (2*i+1))) * F) =
      (∏ i ∈ range N, (1+(X : PowerSeries ℤ)^(i+1))) * diagEval F := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, mul_comm _ (1+term _ _), mul_assoc,
      diagEval_positive_factor (mul_positive_factors hF N), ih,prod_range_succ]
    ring

theorem diagEval_even_product {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    diagEval ((∏ i ∈ range N, (1-term 0 (2*i+2))) * F) =
      (∏ i ∈ range N, (1-(X : PowerSeries ℤ)^(i+1))) * diagEval F := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, mul_comm _ (1-term _ _), mul_assoc,
      diagEval_even_factor (mul_even_factors hF N), ih,prod_range_succ]
    ring

end A000521DiagonalSupport

namespace A000521DiagonalSupport
open PowerSeries Finset
theorem diagEval_finiteJTP (N : ℕ) :
    diagEval (finiteJTP N) =
      (∏ i ∈ range N, (1-(X : PowerSeries ℤ)^(i+1))) *
      ((∏ i ∈ range N, (1+(X : PowerSeries ℤ)^(i+1))) *
       (∏ i ∈ range N, (1+(X : PowerSeries ℤ)^i))) := by
  have he : qPoch (q^2) (q^2) N = ∏ i ∈ range N, (1-term 0 (2*i+2)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    simp only [term, LaurentPolynomial.T_zero, map_one, one_mul]
    change 1-(X : R)^2*((X : R)^2)^i = 1-X^(2*i+2)
    rw [←pow_mul, ←pow_add, add_comm 2 (2*i)]
  have hp : qPoch (-q*a) (q^2) N = ∏ i ∈ range N, (1+term 1 (2*i+1)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    change 1 - (-(X : R) * C (LaurentPolynomial.T 1)) * (X^2)^i =
      1 + C (LaurentPolynomial.T 1) * X^(2*i+1)
    rw [← pow_mul, pow_succ]
    ring
  have hn : qPoch (-q*aI) (q^2) N = ∏ i ∈ range N, (1+term (-1) (2*i+1)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    change 1 - (-(X : R) * C (LaurentPolynomial.T (-1))) * (X^2)^i =
      1 + C (LaurentPolynomial.T (-1)) * X^(2*i+1)
    rw [← pow_mul, pow_succ]
    ring
  rw [finiteJTP, he, hp, hn, mul_assoc]
  rw [diagEval_even_product (mul_positive_factors (negative_factors_parabola N).1 N),
    diagEval_positive_product (negative_factors_parabola N).1, diagEval_negative_product]

theorem coeff_diagEval_lhs_eq_partial {d N : ℕ} (h : 3*d+2 ≤ N) :
    coeff d (diagEval lhs) = coeff d (diagEval (finiteJTP N)) := by
  simp only [diagEval, coeff_mk]
  apply sum_congr rfl
  intro j hj
  rw [coeff_lhs_eq_finiteJTP (lt_of_lt_of_le (mem_range.mp hj) h)]

end A000521DiagonalSupport

namespace A000521TriangularConclude
open PowerSeries Finset A000521DiagonalSupport
attribute [local instance] piTop

noncomputable def psiZ : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun d => if ∃ k : ℕ, k*(k+1)/2=d then 1 else 0

private theorem coeff_coeff_rhs (j : ℕ) (m : ℤ) :
    (coeff j rhs).coeff m = if m.natAbs^2=j then 1 else 0 := by
  classical
  rw [rhs, summable_rhs_terms.map_tsum (coeff j) (PowerSeries.WithPiTopology.continuous_coeff _ j)]
  simp_rw [show q = (X : R) from rfl, coeff_C_mul_X_pow]
  let S := (finite_natAbs_sq_le j).toFinset
  rw [tsum_eq_sum (s := S) (fun u hu => if_neg (by
    intro he
    apply hu
    change u ∈ (finite_natAbs_sq_le j).toFinset
    simp [he]))]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m.natAbs^2=j
  · rw [if_pos hm, sum_eq_single m]
    · simp [hm]
    · intro u _ hu
      by_cases hj : j=u.natAbs^2 <;> simp [hj,hu]
    · intro h
      exfalso
      apply h
      change m ∈ (finite_natAbs_sq_le j).toFinset
      simp [hm]
  · rw [if_neg hm]
    apply sum_eq_zero
    intro u _
    by_cases hj : j=u.natAbs^2
    · rw [if_pos hj,LaurentPolynomial.T_apply,if_neg]
      intro hu
      subst u
      exact hm hj.symm
    · simp [hj]

private theorem cast_natAbs_sq (m : ℤ) : ((m.natAbs ^ 2 : ℕ) : ℤ) = m^2 := by
  rw [Nat.cast_pow]
  rcases Int.natAbs_eq m with hm | hm
  · exact congrArg (fun x : ℤ => x^2) hm.symm
  · calc
      _ = (-(m.natAbs : ℤ))^2 := (neg_sq _).symm
      _ = m^2 := congrArg (fun x : ℤ => x^2) hm.symm

private theorem tri_double {k d : ℕ} (h : k*(k+1)/2=d) :
    (k : ℤ)*((k : ℤ)+1)=2*(d : ℤ) := by
  have he := (Nat.even_mul_succ_self k).two_dvd
  exact_mod_cast (show k*(k+1)=2*d by omega)

private theorem exists_tri_of_weight {m : ℤ} {d : ℕ}
    (h : m*(m+1)=2*(d : ℤ)) : ∃ k : ℕ, k*(k+1)/2=d := by
  have hk : ∃ k : ℕ, (k : ℤ)*((k : ℤ)+1)=2*(d : ℤ) := by
    by_cases hm : 0 ≤ m
    · exact ⟨m.toNat,by simpa only [Int.toNat_of_nonneg hm] using h⟩
    · let k := (-m-1).toNat
      have hh : (k : ℤ) = -m-1 := by dsimp [k]; omega
      refine ⟨k,?_⟩
      rw [hh]
      nlinarith
  obtain ⟨k,hk⟩ := hk
  have hh : k*(k+1)=2*d := by exact_mod_cast hk
  exact ⟨k,by omega⟩

private theorem diag_indicator_pair {k d j : ℕ} (hk : k*(k+1)/2=d) :
    (2*(d : ℤ)-(j : ℤ)).natAbs^2=j ↔ j=k^2 ∨ j=(k+1)^2 := by
  let m : ℤ := 2*(d : ℤ)-(j : ℤ)
  have he := tri_double hk
  change m.natAbs^2=j ↔ _
  constructor
  · intro hm
    have hh := cast_natAbs_sq m
    rw [hm] at hh
    have hprod : (m-(k : ℤ))*(m+(k : ℤ)+1)=0 := by dsimp [m] at *; nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · have h' : (j : ℤ) = (k : ℤ)^2 := by nlinarith [show m=(k : ℤ) by omega]
      exact Or.inl (by exact_mod_cast h')
    · have h' : (j : ℤ) = ((k : ℤ)+1)^2 := by nlinarith [show m= -((k : ℤ)+1) by omega]
      exact Or.inr (by exact_mod_cast h')
  · intro h
    have hm : m^2 = (j : ℤ) := by
      rcases h with rfl | rfl
      · have hh : 2*(d : ℤ)-(k : ℤ)^2=(k : ℤ) := by nlinarith
        dsimp only [m]
        push_cast
        rw [hh]
      · have hh : 2*(d : ℤ)-((k : ℤ)+1)^2=-((k : ℤ)+1) := by nlinarith
        dsimp only [m]
        push_cast
        rw [hh,neg_sq]
    exact_mod_cast ((cast_natAbs_sq m).trans hm)

theorem diagEval_rhs_eq_two_mul_psiZ : diagEval rhs = 2*psiZ := by
  classical
  ext d
  rw [two_mul,map_add,diagEval,psiZ,coeff_mk,coeff_mk]
  simp_rw [coeff_coeff_rhs]
  by_cases hk : ∃ k : ℕ, k*(k+1)/2=d
  · rw [if_pos hk]
    obtain ⟨k,hk⟩ := hk
    simp_rw [diag_indicator_pair hk]
    have hn : k^2 ≠ (k+1)^2 := by
      intro h
      simp only [pow_two] at h
      have hh := Nat.mul_self_inj.mp h
      omega
    have fin (j : ℕ) (hj : j=k^2 ∨ j=(k+1)^2) : j ∈ range (3*d+2) := by
      have hh := (diag_indicator_pair hk).mpr hj
      have hs := cast_natAbs_sq (2*(d : ℤ)-(j : ℤ))
      rw [hh] at hs
      have hb := degree_le_three_mul_add_one (fun _ => hs.symm.le)
        (by omega : (j : ℤ)+(2*(d : ℤ)-(j : ℤ))=2*(d : ℤ))
      exact mem_range.mpr (by omega)
    let S : Finset ℕ := {k^2,(k+1)^2}
    let f (j : ℕ) : ℤ := if j=k^2 ∨ j=(k+1)^2 then 1 else 0
    change (∑ j ∈ range (3*d+2), f j) = 1+1
    have hh : ∑ j ∈ S, f j = ∑ j ∈ range (3*d+2), f j := by
      apply sum_subset
      · intro j hj
        exact fin j (by simpa [S] using hj)
      · intro j _ hj
        apply if_neg
        simpa only [S,mem_insert,mem_singleton] using hj
    rw [← hh]
    unfold S
    rw [sum_insert (by rwa [Finset.mem_singleton]),sum_singleton]
    simp [f]

  · rw [if_neg hk,add_zero]
    apply sum_eq_zero
    intro j _
    apply if_neg
    intro hm
    apply hk
    let m : ℤ := 2*(d : ℤ)-(j : ℤ)
    have hh := cast_natAbs_sq m
    change m.natAbs^2=j at hm
    rw [hm] at hh
    exact exists_tri_of_weight (m := m) (by dsimp [m] at *; nlinarith)

end A000521TriangularConclude

namespace A000521TriangularConclude
open PowerSeries Finset A000521DiagonalSupport

noncomputable def eulerTrunc {B : Type*} [CommRing B] (d e N : ℕ) : PowerSeries B :=
  ∏ k ∈ range N, (1-X^((k+1)*d))^e

noncomputable def eulerSeries {B : Type*} [CommRing B] (d e : ℕ) : PowerSeries B :=
  PowerSeries.mk fun n => coeff n (eulerTrunc d e n)

private theorem factor_sub_one {B : Type*} [CommRing B] (x : PowerSeries B) (e : ℕ) :
    ∃ U : PowerSeries B, (1-x)^e=1+x*U := by
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨U,hU⟩ := ih
    refine ⟨U-1-x*U,?_⟩
    rw [pow_succ,hU]
    ring

private theorem trunc_step {B : Type*} [CommRing B] (d e N n : ℕ) (hd : 0<d) (hn : n≤N) :
    coeff n (eulerTrunc d e (N+1) : PowerSeries B) = coeff n (eulerTrunc d e N) := by
  obtain ⟨U,hU⟩ := factor_sub_one ((X : PowerSeries B)^((N+1)*d)) e
  have hlt : n < (N+1)*d := by
    exact (show n<N+1 by omega).trans_le (by simpa using Nat.mul_le_mul_left (N+1) hd)
  simp only [eulerTrunc,prod_range_succ,hU,mul_add,mul_one,map_add]
  rw [mul_left_comm,coeff_X_pow_mul',if_neg (by omega),add_zero]

theorem coeff_eulerTrunc_eq_full {B : Type*} [CommRing B]
    (d e N n : ℕ) (hd : 0<d) (hn : n≤N) :
    coeff n (eulerTrunc d e N : PowerSeries B) = coeff n (eulerSeries d e) := by
  obtain ⟨k,rfl⟩ : ∃ k, N=n+k := ⟨N-n,by omega⟩
  clear hn
  induction k with
  | zero => simp [eulerSeries]
  | succ k ih => rw [Nat.add_succ,trunc_step d e _ n hd (by omega),ih]

private noncomputable def plusProd (N : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ range N, (1+X^(i+1))

private theorem minus_mul_plus (N : ℕ) :
    eulerTrunc 1 1 N * plusProd N = (eulerTrunc 2 1 N : PowerSeries ℤ) := by
  unfold eulerTrunc plusProd
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [pow_one,mul_one]
  rw [pow_mul]
  ring

private theorem trunc_pow {B : Type*} [CommRing B] (d e N : ℕ) :
    (eulerTrunc d 1 N : PowerSeries B)^e = eulerTrunc d e N := by
  simp only [eulerTrunc, Finset.prod_pow, pow_one]

private theorem finite_match (N : ℕ) :
    diagEval (finiteJTP (N+1)) * eulerTrunc 1 1 N =
      (2 : PowerSeries ℤ)*eulerTrunc 2 2 N*(1-X^(2*(N+1))) := by
  have hP : (∏ i ∈ range (N+1), (1+(X : PowerSeries ℤ)^i)) = 2*plusProd N := by
    rw [prod_range_succ',pow_zero,plusProd,mul_comm]
    ring
  have hE : (∏ i ∈ range (N+1), (1-(X : PowerSeries ℤ)^(i+1))) =
      eulerTrunc 1 1 N*(1-X^(N+1)) := by
    rw [prod_range_succ]
    simp [eulerTrunc]
  have hP' : (∏ i ∈ range (N+1), (1+(X : PowerSeries ℤ)^(i+1))) =
      plusProd N*(1+X^(N+1)) := by rw [prod_range_succ,plusProd]
  rw [diagEval_finiteJTP,hP,hE,hP',← trunc_pow (B := ℤ) 2 2 N,← minus_mul_plus N]
  rw [show 2*(N+1)=(N+1)*2 by omega,pow_mul]
  ring

theorem triangular_integral :
    psiZ * eulerSeries 1 1 = (eulerSeries 2 2 : PowerSeries ℤ) := by
  ext d
  let N := 3*d+2
  have hdN : d ≤ N := by dsimp [N]; omega
  have he :
      coeff d ((2*psiZ)*eulerSeries 1 1) =
        coeff d (diagEval (finiteJTP (N+1))*eulerTrunc 1 1 N) := by
    rw [← diagEval_rhs_eq_two_mul_psiZ, diagEval_rhs_eq_lhs, coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_diagEval_lhs_eq_partial (show 3*p.1+2 ≤ N+1 by dsimp [N]; omega),
      coeff_eulerTrunc_eq_full 1 1 N p.2 (by decide) (by omega)]
  have he2 :
      coeff d (diagEval (finiteJTP (N+1))*eulerTrunc 1 1 N) =
        coeff d ((2 : PowerSeries ℤ)*eulerSeries 2 2) := by
    rw [finite_match, mul_sub,mul_one,map_sub,
      mul_comm _ ((X : PowerSeries ℤ)^ (2*(N+1))),coeff_X_pow_mul',if_neg (by omega),sub_zero]
    simp only [two_mul,map_add,coeff_eulerTrunc_eq_full 2 2 N d (by decide) hdN]
  have hh := he.trans he2
  rw [mul_assoc] at hh
  simp only [two_mul,map_add] at hh
  omega

end A000521TriangularConclude

namespace A000521TriangularConclude
open PowerSeries Finset

noncomputable def psiSeries {B : Type*} [CommRing B] : PowerSeries B := by
  classical
  exact PowerSeries.mk fun n => if ∃ k : ℕ, k*(k+1)/2=n then 1 else 0

private theorem map_psi {B : Type*} [CommRing B] :
    PowerSeries.map (Int.castRingHom B) psiZ = psiSeries := by
  ext n
  rw [coeff_map,psiZ,psiSeries,coeff_mk,coeff_mk]
  split_ifs <;> simp

private theorem map_eulerTrunc {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (d e N : ℕ) :
    PowerSeries.map f (eulerTrunc d e N) = eulerTrunc d e N := by
  simp only [eulerTrunc,map_prod,map_pow,map_sub,map_one,map_X]

theorem map_eulerSeries {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (d e : ℕ) :
    PowerSeries.map f (eulerSeries d e) = eulerSeries d e := by
  ext n
  rw [coeff_map,eulerSeries,eulerSeries,coeff_mk,coeff_mk,←coeff_map,map_eulerTrunc]

theorem euler_pow {B : Type*} [CommRing B] {d : ℕ} (hd : 0<d) (e : ℕ) :
    (eulerSeries d 1 : PowerSeries B)^e = eulerSeries d e := by
  have h (e g : ℕ) : (eulerSeries d e : PowerSeries B)*eulerSeries d g = eulerSeries d (e+g) := by
    ext n
    have hh : (eulerTrunc d e n : PowerSeries B)*eulerTrunc d g n = eulerTrunc d (e+g) n := by
      unfold eulerTrunc
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ _ => (pow_add _ _ _).symm
    have hc := congrArg (coeff n) hh
    rw [coeff_mul] at hc ⊢
    rw [← coeff_eulerTrunc_eq_full d (e+g) n n hd le_rfl,←hc]
    apply sum_congr rfl
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_eulerTrunc_eq_full d e n p.1 hd (by omega),
      coeff_eulerTrunc_eq_full d g n p.2 hd (by omega)]
  induction e with
  | zero =>
    rw [pow_zero]
    ext n
    simp [eulerSeries,eulerTrunc,coeff_one]
  | succ e ih => rw [pow_succ,ih,h]

private theorem expand_euler {B : Type*} [CommRing B] (e : ℕ) :
    (expand 2 (by decide) (eulerSeries 1 e) : PowerSeries B) = eulerSeries 2 e := by
  have h (N : ℕ) : (expand 2 (by decide) (eulerTrunc 1 e N) : PowerSeries B) = eulerTrunc 2 e N := by
    unfold eulerTrunc
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    simp [map_pow,map_sub,←pow_mul,Nat.mul_comm]
  ext n
  rw [← coeff_eulerTrunc_eq_full 2 e n n (by decide) le_rfl,←h n,coeff_expand,coeff_expand]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn,if_pos hn,coeff_eulerTrunc_eq_full 1 e n (n/2) (by decide) (by omega)]
  · simp [hn]

theorem triangular_over_ring {B : Type*} [CommRing B] :
    (psiSeries : PowerSeries B) * eulerSeries 1 1 =
      (expand 2 (by decide) (eulerSeries 1 1))^2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom B)) triangular_integral
  rw [map_mul,map_psi,map_eulerSeries,map_eulerSeries] at h
  rw [expand_euler,euler_pow (by decide)]
  exact h

theorem triangular_mod2_full :
    (psiSeries : PowerSeries (ZMod 2)) = eulerSeries 1 3 := by
  have h := triangular_over_ring (B := ZMod 2)
  rw [expand_euler,euler_pow (by decide)] at h
  have he : (eulerSeries 2 2 : PowerSeries (ZMod 2)) = eulerSeries 1 4 := by
    ext n
    simp only [eulerSeries,coeff_mk]
    apply congrArg (coeff n)
    unfold eulerTrunc
    apply prod_congr rfl
    intro i _
    let x := (X : PowerSeries (ZMod 2))^(i+1)
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      change C (2 : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 by decide,map_zero]
    rw [pow_mul,mul_one]
    change (1-x^2)^2 = (1-x)^4
    have hh : (1-x)^2 = 1-x^2 := by
      calc
        _ = 1-x^2+2*(x^2-x) := by ring
        _ = _ := by rw [h2,zero_mul,add_zero]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hh]
  rw [he,← euler_pow (by decide : 0 < 1) 4,show (4:ℕ)=3+1 by decide,pow_succ,
    euler_pow (by decide : 0 < 1)] at h
  let F : PowerSeries (ZMod 2) := eulerSeries 1 1
  have hF : constantCoeff F = 1 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp [F,eulerSeries,eulerTrunc]
  have hi : F*invOfUnit F 1=1 := mul_invOfUnit F 1 (by simpa using hF)
  have hc := congrArg (fun P : PowerSeries (ZMod 2) => P * invOfUnit F 1) h
  change ((psiSeries : PowerSeries (ZMod 2))* F)*invOfUnit F 1 =
    (eulerSeries 1 3 * F)*invOfUnit F 1 at hc
  simpa only [mul_assoc,hi,mul_one] using hc

end A000521TriangularConclude


namespace A000521TriangularConclude
open PowerSeries A000521Mod32Denominator A000521InnerMod8
theorem triangularProductMod8 : A000521InnerMod8.TriangularProductMod8 := by
  have h : psi32 * full 1 1 = (expand 2 (by decide) (full 1 1))^2 :=
    triangular_over_ring (B := ZMod 32)
  have hh := congrArg (PowerSeries.map reduce8) h
  rw [map_mul,map_pow,map_expand] at hh
  exact hh

theorem jacobiMod2 : A000521CorrectionMod2.psi2 = A000521CorrectionMod2.full2 1 3 :=
  triangular_mod2_full

end A000521TriangularConclude

namespace A000521ThetaDuplication
open PowerSeries Finset A000521TriangularConclude
abbrev R8 := PowerSeries (ZMod 8)
local notation "negX" => PowerSeries.rescale (-1 : ZMod 8)
local notation "E₂" => PowerSeries.expand 2 (by decide) (R := ZMod 8)
local notation "X₈" => (PowerSeries.X : R8)

private noncomputable def oddEuler (d N : ℕ) : R8 :=
  ∏ i ∈ range N, (1-X₈^((2*i+1)*d))

private theorem split_euler (d N : ℕ) :
    (eulerTrunc d 1 (2*N) : R8) = eulerTrunc (d*2) 1 N * oddEuler d N := by
  induction N with
  | zero => simp [eulerTrunc,oddEuler]
  | succ N ih =>
    simp only [eulerTrunc,oddEuler,pow_one] at ih ⊢
    rw [show 2*(N+1)=(2*N+1)+1 by omega,
      prod_range_succ _ (2*N+1),prod_range_succ _ (2*N),ih]
    simp only [prod_range_succ _ N]
    rw [show ((2*N+1)+1)*d = (N+1)*(d*2) by ring]
    ring

private theorem fixed_even_euler (N : ℕ) :
    negX (eulerTrunc 2 1 N) = eulerTrunc 2 1 N := by
  unfold eulerTrunc
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  simp only [pow_one,map_sub,map_one,map_pow,rescale_neg_one_X]
  have h : Even ((i+1)*2) := ⟨i+1,by omega⟩
  rw [h.neg_pow]

private theorem odd_pair_euler (N : ℕ) :
    negX (oddEuler 1 N) * oddEuler 1 N = oddEuler 2 N := by
  unfold oddEuler
  rw [map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [mul_one,map_sub,map_one,map_pow,rescale_neg_one_X]
  have h : Odd (2*i+1) := ⟨i,rfl⟩
  rw [h.neg_pow,pow_mul]
  ring

theorem finite_sign_euler (N : ℕ) :
    negX (eulerTrunc 1 1 (2*N)) * eulerTrunc 1 1 (2*N) * eulerTrunc 4 1 N =
      (eulerTrunc 2 1 N : R8)^2 * eulerTrunc 2 1 (2*N) := by
  rw [split_euler 1 N, split_euler 2 N,map_mul]
  simp only [show 1*2=2 by decide,show 2*2=4 by decide,fixed_even_euler]
  rw [← odd_pair_euler]
  ring

private theorem agree_mul8 {P P' Q Q' : R8} {n : ℕ}
    (hP : ∀ i≤n, coeff i P=coeff i P') (hQ : ∀ i≤n, coeff i Q=coeff i Q') :
    ∀ i≤n, coeff i (P*Q)=coeff i (P'*Q') := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hP _ (by omega),hQ _ (by omega)]

theorem full_sign_euler :
    negX (eulerSeries 1 1) * eulerSeries 1 1 * eulerSeries 4 1 =
      (eulerSeries 2 1 : R8)^3 := by
  ext n
  have h1 : ∀ i≤n, coeff i (eulerTrunc 1 1 (2*n) : R8)=coeff i (eulerSeries 1 1) :=
    fun i hi => coeff_eulerTrunc_eq_full 1 1 (2*n) i (by decide) (by omega)
  have h2 : ∀ i≤n, coeff i (eulerTrunc 2 1 n : R8)=coeff i (eulerSeries 2 1) :=
    fun i hi => coeff_eulerTrunc_eq_full 2 1 n i (by decide) hi
  have h2' : ∀ i≤n, coeff i (eulerTrunc 2 1 (2*n) : R8)=coeff i (eulerSeries 2 1) :=
    fun i hi => coeff_eulerTrunc_eq_full 2 1 (2*n) i (by decide) (by omega)
  have h4 : ∀ i≤n, coeff i (eulerTrunc 4 1 n : R8)=coeff i (eulerSeries 4 1) :=
    fun i hi => coeff_eulerTrunc_eq_full 4 1 n i (by decide) hi
  have hh : ∀ i≤n, coeff i (negX (eulerTrunc 1 1 (2*n)))=coeff i (negX (eulerSeries 1 1)) := by
    intro i hi
    rw [coeff_rescale,coeff_rescale,h1 i hi]
  have hl := agree_mul8 (agree_mul8 hh h1) h4 n le_rfl
  have hr := agree_mul8 (agree_mul8 h2 h2) h2' n le_rfl
  rw [← hl,finite_sign_euler,pow_two,hr,show (eulerSeries 2 1 : R8) *
    eulerSeries 2 1 * eulerSeries 2 1 = eulerSeries 2 1 ^ 3 by ring]

private theorem euler_expand_two8 {d : ℕ} (hd : 0<d) :
    E₂ (eulerSeries d 1) = eulerSeries (d*2) 1 := by
  have hh (N : ℕ) : E₂ (eulerTrunc d 1 N) = eulerTrunc (d*2) 1 N := by
    unfold eulerTrunc
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    simp only [pow_one,map_sub,map_one,map_pow,expand_X]
    rw [←pow_mul,show 2*((i+1)*d) = (i+1)*(d*2) by ring]
  ext n
  rw [← coeff_eulerTrunc_eq_full (d*2) 1 n n (by omega) le_rfl,← hh n,
    coeff_expand,coeff_expand]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn,if_pos hn,coeff_eulerTrunc_eq_full d 1 n (n/2) hd (by omega)]
  · simp [hn]

theorem negateX_expand_two (P : R8) : negX (E₂ P) = E₂ P := by
  ext n
  rw [coeff_rescale]
  by_cases hn : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [pow_mul,show ((-1 : ZMod 8)^2)=1 by decide,one_pow,one_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hn,mul_zero]

end A000521ThetaDuplication


namespace A000521ThetaDuplication
open PowerSeries A000521InnerMod8 A000521Mod32Denominator A000521TriangularConclude
local notation "negX" => PowerSeries.rescale (-1 : ZMod 8)
local notation "E₂" => PowerSeries.expand 2 (by decide) (R := ZMod 8)

theorem negateX_theta48 : negX theta48 = theta38 := by
  ext n
  rw [coeff_rescale,theta48,theta38,coeff_map,coeff_map,theta4,theta3,coeff_mk,coeff_mk]
  by_cases hn : n=0
  · simp [hn]
  · by_cases hs : n.sqrt^2=n
    · simp [hn,hs,show reduce8 (2 : ZMod 32)=2 by decide]
      have hsum : n+n.sqrt=n.sqrt*(n.sqrt+1) := by rw [Nat.mul_add,mul_one,←pow_two,hs]
      have hp : Even (n+n.sqrt) := by rw [hsum]; exact Nat.even_mul_succ_self _
      calc
        _ = 2*(-1 : ZMod 8)^(n+n.sqrt) := by rw [pow_add]; ring
        _ = _ := by rw [hp.neg_one_pow,mul_one]
    · simp [hn,hs]

theorem gaussMod8 : F8^2 = E₂ F8 * theta48 := by
  have h := congrArg (PowerSeries.map reduce8)
    (show (full 1 1)^2 = _ from A000521GaussFromJTP.gaussMod32)
  rw [map_pow,map_mul,map_expand] at h
  exact h

theorem sign_euler_F8 : negX F8 * F8 * E₂ (E₂ F8) = (E₂ F8)^3 := by
  have he : F8 = (eulerSeries 1 1 : R8) := map_eulerSeries reduce8 1 1
  rw [he,euler_expand_two8 (d := 1) (by decide),
    euler_expand_two8 (d := 2) (by decide)]
  exact full_sign_euler

theorem thetaDuplicationMod8 : ThetaDuplicationMod8 := by
  have hG := congrArg negX gaussMod8
  rw [map_pow,map_mul,negateX_expand_two,negateX_theta48] at hG
  have hψ : psi8*F8=(E₂ F8)^2 := triangularProductMod8
  have hE := congrArg E₂ hψ
  rw [map_mul,map_pow] at hE
  let A := E₂ F8
  let B := E₂ A
  let K := F8^2*A^2
  have hK : constantCoeff K = 1 := by
    have hF : constantCoeff F8=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [F8,full,A000521Mod32Denominator.trunc,coeff_map]
    simp [K,A,map_mul,map_pow,constantCoeff_expand,hF]
  have hi : K*invOfUnit K 1=1 := mul_invOfUnit K 1 (by simpa using hK)
  have hc : (theta38*E₂ psi8)*K = psi8^2*K := by
    calc
      _ = ((A*theta38)*(E₂ psi8*A))*F8^2 := by dsimp [K]; ring
      _ = (negX F8*F8*B)^2 := by
        dsimp only [A,B]
        rw [← hG,hE]
        ring
      _ = A^6 := by dsimp only [A,B]; rw [sign_euler_F8]; ring
      _ = (psi8*F8)^2*A^2 := by dsimp only [A]; rw [hψ]; ring
      _ = _ := by dsimp [K]; ring
  have he := congrArg (fun P : R8 => P*invOfUnit K 1) hc
  change theta38 * E₂ psi8 = psi8^2
  simpa only [mul_assoc,hi,mul_one] using he

end A000521ThetaDuplication

namespace A000521DiagonalSupport
open PowerSeries Finset

/-- On the even diagonal, the parity of the Laurent exponent is the parity
    of the original power-series degree. This avoids integer powers in ℤ. -/
noncomputable def diagAltEval (F : R) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ j ∈ range (3*d+2), (-1 : ℤ)^j * (coeff j F).coeff (2*(d : ℤ)-(j : ℤ))

noncomputable def diagAltDeriv (F : R) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ j ∈ range (3*d+2), (-1 : ℤ)^j * (2*(d : ℤ)-(j : ℤ)) *
      (coeff j F).coeff (2*(d : ℤ)-(j : ℤ))

theorem coeff_diagAltDeriv_of_cutoff {F : R} (hF : ParabolaSupported F) {d N : ℕ}
    (hN : 3*d+2 ≤ N) :
    coeff d (diagAltDeriv F) = ∑ j ∈ range N, (-1 : ℤ)^j *
      (2*(d : ℤ)-(j : ℤ)) * (coeff j F).coeff (2*(d : ℤ)-(j : ℤ)) := by
  rw [diagAltDeriv, coeff_mk]
  apply sum_subset (range_mono hN)
  intro j _ hj
  rw [diagonal_tail_zero hF (show 3*d+1 < j by
    rw [mem_range] at hj
    omega), mul_zero]

/-- At the signed diagonal the first negative factor vanishes, and its
    logarithmic derivative is 1. The support hypotheses justify the cutoff. -/
theorem diagAltDeriv_first_factor {V : R} (hV : ParabolaSupported V)
    (hProd : ParabolaSupported ((1+term (-1) 1)*V)) :
    diagAltDeriv ((1+term (-1) 1)*V) = diagAltEval V := by
  ext d
  let L := 3*d+2
  rw [coeff_diagAltDeriv_of_cutoff hProd (show 3*d+2 ≤ L+1 by dsimp [L]; omega),
    diagAltEval, coeff_mk]
  change (∑ j ∈ range (L+1), (-1 : ℤ)^j * (2*(d : ℤ)-(j : ℤ)) *
    (coeff j ((1+term (-1) 1)*V)).coeff (2*(d : ℤ)-(j : ℤ))) =
    ∑ j ∈ range L, (-1 : ℤ)^j * (coeff j V).coeff (2*(d : ℤ)-(j : ℤ))
  simp only [add_mul, one_mul, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, mul_add, sum_add_distrib]
  have hlast := diagonal_tail_zero hV (d := d) (j := L) (by dsimp [L]; omega)
  conv_lhs =>
    lhs
    rw [sum_range_succ, hlast, mul_zero, add_zero]
  have hshift :
      (∑ j ∈ range (L+1), (-1 : ℤ)^j * (2*(d : ℤ)-(j : ℤ)) *
        (coeff j (term (-1) 1*V)).coeff (2*(d : ℤ)-(j : ℤ))) =
      ∑ j ∈ range L, (-1 : ℤ)^(j+1) * (2*(d : ℤ)-((j : ℤ)+1)) *
        (coeff j V).coeff (2*(d : ℤ)-(j : ℤ)) := by
    rw [sum_range_succ']
    simp only [coeff_term_mul, if_neg (by omega : ¬ (1 : ℕ) ≤ 0), mul_zero, add_zero]
    apply sum_congr rfl
    intro j _
    rw [if_pos (by omega : 1 ≤ j+1), Nat.add_sub_cancel]
    rw [show (2*(d : ℤ)-((j+1 : ℕ) : ℤ))-(-1) = 2*(d : ℤ)-(j : ℤ) by omega]
    exact congrArg (fun w : ℤ => (-1 : ℤ)^(j+1) * (2*(d : ℤ)-w) *
      (coeff j V).coeff (2*(d : ℤ)-(j : ℤ))) (by simp only [Nat.cast_add, Nat.cast_one])
  rw [hshift, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

end A000521DiagonalSupport

namespace A000521DiagonalSupport
open PowerSeries Finset

private theorem coeff_diagAltEval_of_cutoff {F : R} (hF : ParabolaSupported F) {d N : ℕ}
    (hN : 3*d+2 ≤ N) :
    coeff d (diagAltEval F) = ∑ j ∈ range N, (-1 : ℤ)^j *
      (coeff j F).coeff (2*(d : ℤ)-(j : ℤ)) := by
  rw [diagAltEval, coeff_mk]
  apply sum_subset (range_mono hN)
  intro j _ hj
  rw [diagonal_tail_zero hF (show 3*d+1 < j by
    rw [mem_range] at hj
    omega), mul_zero]

private theorem alt_add (F G : R) : diagAltEval (F+G) = diagAltEval F+diagAltEval G := by
  ext d
  simp only [diagAltEval, coeff_mk, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, mul_add, sum_add_distrib]

private theorem alt_neg (F : R) : diagAltEval (-F) = -diagAltEval F := by
  ext d
  simp only [diagAltEval, coeff_mk, map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    mul_neg, sum_neg_distrib]

private theorem alt_one : diagAltEval (1 : R) = 1 := by
  ext d
  rw [coeff_one,diagAltEval,coeff_mk]
  by_cases hd : d=0
  · subst d
    simp [Finset.sum_range_succ, coeff_one, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  · rw [if_neg hd]
    apply sum_eq_zero
    intro j _
    by_contra hn
    obtain ⟨hj,hm⟩ := coeff_one_indices j _ (right_ne_zero_of_mul hn)
    omega

private theorem alt_shift {F : R} (hF : ParabolaSupported F) {m : ℤ} {k e : ℕ}
    (hew : (k : ℤ)+m = 2*(e : ℤ))
    (hP : ParabolaSupported (term m k*F)) :
    diagAltEval (term m k*F) =
      C ((-1 : ℤ)^k) * ((X : PowerSeries ℤ)^e * diagAltEval F) := by
  ext d
  rw [coeff_C_mul,coeff_X_pow_mul']
  by_cases hd : e ≤ d
  · rw [if_pos hd, coeff_diagAltEval_of_cutoff hP
      (show 3*d+2 ≤ k+max (3*d+2) (3*(d-e)+2) by omega),sum_range_add]
    have hz : (∑ j ∈ range k, (-1 : ℤ)^j * (coeff j (term m k*F)).coeff
      (2*(d : ℤ)-(j : ℤ))) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [coeff_term_mul, if_neg (by have := mem_range.mp hj; omega),mul_zero]
    rw [hz,zero_add,coeff_diagAltEval_of_cutoff hF (le_max_right _ _),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_term_mul,if_pos (by omega),show k+j-k=j by omega,pow_add,
      show 2*(d : ℤ)-((k+j : ℕ) : ℤ)-m = 2*((d-e : ℕ) : ℤ)-(j : ℤ) by omega,mul_assoc]
  · rw [if_neg hd,mul_zero,diagAltEval,coeff_mk]
    apply sum_eq_zero
    intro j _
    rw [coeff_term_mul]
    by_cases hj : k ≤ j
    · rw [if_pos hj]
      by_contra hn
      have hh := nonneg_weight hF (right_ne_zero_of_mul hn)
      omega
    · rw [if_neg hj,mul_zero]

private theorem alt_odd_sign (i : ℕ) : (-1 : ℤ)^(2*i+1) = -1 := by
  have h : Odd (2*i+1) := ⟨i,rfl⟩
  exact h.neg_one_pow

private theorem alt_even_sign (i : ℕ) : (-1 : ℤ)^(2*i+2) = 1 := by
  have h : Even (2*i+2) := ⟨i+1,by omega⟩
  exact h.neg_one_pow

private theorem alt_negative_factor {F : R} {i : ℕ} (hF : ParabolaSupported F)
    (hi : MinLaurentBound i F) :
    diagAltEval (F*(1+term (-1) (2*i+1))) =
      (1-(X : PowerSeries ℤ)^i)*diagAltEval F := by
  rw [mul_add,mul_one,mul_comm F (term _ _),alt_add,
    alt_shift hF (show ((2*i+1 : ℕ) : ℤ)+(-1) = 2*(i : ℤ) by omega)
      (neg_factor_shift_support hF hi),alt_odd_sign,map_neg,map_one,neg_one_mul,sub_mul,one_mul]
  rfl

private theorem alt_positive_factor {F : R} (hF : ParabolaSupported F) (i : ℕ) :
    diagAltEval ((1+term 1 (2*i+1))*F) =
      (1-(X : PowerSeries ℤ)^(i+1))*diagAltEval F := by
  rw [add_mul,one_mul,alt_add,
    alt_shift hF (show ((2*i+1 : ℕ) : ℤ)+1 = 2*((i+1 : ℕ) : ℤ) by omega)
      (mul_nonneg_term_parabola hF (by decide) _),alt_odd_sign,map_neg,map_one,neg_one_mul,
    sub_mul,one_mul]
  rfl

private theorem alt_even_factor {F : R} (hF : ParabolaSupported F) (i : ℕ) :
    diagAltEval ((1-term 0 (2*i+2))*F) =
      (1-(X : PowerSeries ℤ)^(i+1))*diagAltEval F := by
  rw [sub_mul,one_mul,sub_eq_add_neg,alt_add,alt_neg,
    alt_shift hF (show ((2*i+2 : ℕ) : ℤ)+0 = 2*((i+1 : ℕ) : ℤ) by omega)
      (mul_nonneg_term_parabola hF (by decide) _),alt_even_sign,map_one,one_mul,
    sub_mul,one_mul]
  rfl

private noncomputable def altTail (N : ℕ) : R := ∏ i ∈ range N, (1+term (-1) (2*(i+1)+1))
private theorem altTail_support (N : ℕ) :
    ParabolaSupported (altTail N) ∧ MinLaurentBound (N+1) (altTail N) := by
  induction N with
  | zero =>
    simp only [altTail,range_zero,prod_empty]
    refine ⟨one_parabola,?_⟩
    intro j m h
    obtain ⟨_,rfl⟩ := coeff_one_indices j m h
    omega
  | succ N ih =>
    rw [show altTail (N+1) = altTail N*(1+term (-1) (2*(N+1)+1)) by
      simp only [altTail,prod_range_succ]]
    exact step_neg_factor ih.1 ih.2

private noncomputable def minusProd (N : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ range N, (1-X^(i+1))


private theorem minusProd_succ (N : ℕ) :
    minusProd (N+1) = minusProd N*(1-X^(N+1)) := by
  simp only [minusProd,prod_range_succ]

private theorem alt_tail (N : ℕ) : diagAltEval (altTail N) = minusProd N := by
  induction N with
  | zero => simpa only [altTail,minusProd,range_zero,prod_empty] using alt_one
  | succ N ih =>
    rw [show altTail (N+1) = altTail N*(1+term (-1) (2*(N+1)+1)) by
      simp only [altTail,prod_range_succ],alt_negative_factor (altTail_support N).1
      (altTail_support N).2,ih,minusProd_succ]
    exact mul_comm _ _

private theorem alt_positive_product {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    diagAltEval ((∏ i ∈ range N, (1+term 1 (2*i+1))) * F) =
      minusProd N * diagAltEval F := by
  induction N with
  | zero => simp [minusProd]
  | succ N ih =>
    rw [prod_range_succ,mul_comm _ (1+term _ _),mul_assoc,
      alt_positive_factor (mul_positive_factors hF N),ih,minusProd_succ]
    ring

private theorem alt_even_product {F : R} (hF : ParabolaSupported F) (N : ℕ) :
    diagAltEval ((∏ i ∈ range N, (1-term 0 (2*i+2))) * F) =
      minusProd N * diagAltEval F := by
  induction N with
  | zero => simp [minusProd]
  | succ N ih =>
    rw [prod_range_succ,mul_comm _ (1-term _ _),mul_assoc,
      alt_even_factor (mul_even_factors hF N),ih,minusProd_succ]
    ring

theorem diagAltDeriv_finiteJTP (N : ℕ) :
    diagAltDeriv (finiteJTP (N+1)) = minusProd (N+1)*(minusProd (N+1)*minusProd N) := by
  let V : R := (∏ i ∈ range (N+1), (1-term 0 (2*i+2))) *
     ((∏ i ∈ range (N+1), (1+term 1 (2*i+1))) * altTail N)
  have he : qPoch (q^2) (q^2) (N+1) = ∏ i ∈ range (N+1), (1-term 0 (2*i+2)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    simp only [term,LaurentPolynomial.T_zero,map_one,one_mul]
    change 1-(X : R)^2*((X : R)^2)^i = 1-X^(2*i+2)
    rw [←pow_mul,←pow_add,add_comm 2 (2*i)]
  have hp : qPoch (-q*a) (q^2) (N+1) = ∏ i ∈ range (N+1), (1+term 1 (2*i+1)) := by
    unfold qPoch
    apply prod_congr rfl
    intro i _
    change 1 - (-(X : R) * C (LaurentPolynomial.T 1)) * (X^2)^i =
      1 + C (LaurentPolynomial.T 1) * X^(2*i+1)
    rw [←pow_mul,pow_succ]
    ring
  have hn : qPoch (-q*aI) (q^2) (N+1) = (1+term (-1) 1)*altTail N := by
    have hh : qPoch (-q*aI) (q^2) (N+1) = ∏ i ∈ range (N+1), (1+term (-1) (2*i+1)) := by
      unfold qPoch
      apply prod_congr rfl
      intro i _
      change 1 - (-(X : R) * C (LaurentPolynomial.T (-1))) * (X^2)^i =
        1 + C (LaurentPolynomial.T (-1)) * X^(2*i+1)
      rw [←pow_mul,pow_succ]
      ring
    rw [hh,prod_range_succ',altTail]
    exact mul_comm _ _
  have hsplit : finiteJTP (N+1) = (1+term (-1) 1)*V := by
    rw [finiteJTP,he,hp,hn]
    dsimp [V]
    ring
  have hv : ParabolaSupported V :=
    mul_even_factors (mul_positive_factors (altTail_support N).1 (N+1)) (N+1)
  have hsup := finiteJTP_parabola (N+1)
  rw [hsplit] at hsup
  rw [hsplit,diagAltDeriv_first_factor hv hsup]
  dsimp [V]
  rw [alt_even_product (mul_positive_factors (altTail_support N).1 (N+1)),
    alt_positive_product (altTail_support N).1,alt_tail]

end A000521DiagonalSupport


namespace A000521TriangularConclude
open PowerSeries Finset A000521DiagonalSupport A000521TwoSquareCount

noncomputable def signedTriangularZ : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun n =>
    if h : ∃ j, tri j = n then
      (-1 : ℤ)^(Nat.find h) * (2*(Nat.find h : ℤ)+1)
    else 0

private theorem neg_one_sq_index (k : ℕ) : (-1 : ℤ)^(k^2) = (-1 : ℤ)^k := by
  rcases Nat.even_or_odd k with h | h
  · have hs : Even (k^2) := h.pow_of_ne_zero (by decide)
    rw [hs.neg_one_pow,h.neg_one_pow]
  · have hs : Odd (k^2) := h.pow
    rw [hs.neg_one_pow,h.neg_one_pow]

theorem diagAltDeriv_rhs : diagAltDeriv rhs = signedTriangularZ := by
  classical
  ext d
  rw [diagAltDeriv,signedTriangularZ,coeff_mk,coeff_mk]
  simp_rw [coeff_coeff_rhs]
  by_cases hk : ∃ k, tri k = d
  · rw [dif_pos hk]
    let k := Nat.find hk
    have hkd : k*(k+1)/2=d := Nat.find_spec hk
    change _ = (-1 : ℤ)^k * (2*(k : ℤ)+1)
    simp_rw [diag_indicator_pair hkd]
    have hn : k^2 ≠ (k+1)^2 := by
      intro h
      simp only [pow_two] at h
      have hh := Nat.mul_self_inj.mp h
      omega
    have fin (j : ℕ) (hj : j=k^2 ∨ j=(k+1)^2) : j ∈ range (3*d+2) := by
      have hh := (diag_indicator_pair hkd).mpr hj
      have hs := cast_natAbs_sq (2*(d : ℤ)-(j : ℤ))
      rw [hh] at hs
      have hb := degree_le_three_mul_add_one (fun _ => hs.symm.le)
        (by omega : (j : ℤ)+(2*(d : ℤ)-(j : ℤ))=2*(d : ℤ))
      exact mem_range.mpr (by omega)
    let S : Finset ℕ := {k^2,(k+1)^2}
    let f (j : ℕ) : ℤ := (-1)^j * (2*(d : ℤ)-(j : ℤ)) *
      (if j=k^2 ∨ j=(k+1)^2 then 1 else 0)
    change (∑ j ∈ range (3*d+2), f j) = _
    have hh : ∑ j ∈ S, f j = ∑ j ∈ range (3*d+2), f j := by
      apply sum_subset
      · intro j hj
        exact fin j (by simpa [S] using hj)
      · intro j _ hj
        have hn' : ¬ (j=k^2 ∨ j=(k+1)^2) := by
          simpa only [S,mem_insert,mem_singleton] using hj
        simp [f,hn']
    rw [←hh]
    unfold S
    rw [sum_insert (by rwa [Finset.mem_singleton]),sum_singleton]
    have htri := tri_double hkd
    have hm1 : 2*(d : ℤ)-((k^2 : ℕ):ℤ) = (k : ℤ) := by
      push_cast
      nlinarith
    have hm2 : 2*(d : ℤ)-(((k+1)^2 : ℕ):ℤ) = -((k : ℤ)+1) := by
      push_cast
      nlinarith
    simp only [f,true_or,or_true,if_true,mul_one,hm1,hm2,neg_one_sq_index]
    rw [pow_succ]
    ring
  · rw [dif_neg hk]
    apply sum_eq_zero
    intro j _
    have hn : ¬ (2*(d : ℤ)-(j : ℤ)).natAbs^2=j := by
      intro hm
      apply hk
      let m : ℤ := 2*(d : ℤ)-(j : ℤ)
      have hh := cast_natAbs_sq m
      change m.natAbs^2=j at hm
      rw [hm] at hh
      exact exists_tri_of_weight (m := m) (by dsimp [m] at *; nlinarith)
    rw [if_neg hn,mul_zero]

theorem diagAltDeriv_lhs : diagAltDeriv lhs = (eulerSeries 1 3 : PowerSeries ℤ) := by
  ext d
  let N := 3*d+2
  have heq : coeff d (diagAltDeriv lhs) = coeff d (diagAltDeriv (finiteJTP (N+1))) := by
    rw [diagAltDeriv,diagAltDeriv,coeff_mk,coeff_mk]
    apply sum_congr rfl
    intro j hj
    rw [coeff_lhs_eq_finiteJTP (j := j) (N := N+1)
      (by have := mem_range.mp hj; change j < 3*d+2+1; omega)]
  rw [heq,diagAltDeriv_finiteJTP]
  have hprod : minusProd (N+1)*(minusProd (N+1)*minusProd N) =
      (eulerTrunc 1 3 N : PowerSeries ℤ)*(1-X^(N+1))^2 := by
    rw [show minusProd (N+1) = minusProd N*(1-X^(N+1)) by
      simp only [minusProd,prod_range_succ]]
    rw [← trunc_pow (B := ℤ) 1 3 N]
    have hh : minusProd N = (eulerTrunc 1 1 N : PowerSeries ℤ) := by
      simp only [minusProd,eulerTrunc,mul_one,pow_one]
    rw [hh]
    ring
  rw [hprod]
  have htail : ∃ U : PowerSeries ℤ, (1-X^(N+1))^2=1+X^(N+1)*U :=
    factor_sub_one _ 2
  obtain ⟨U,hU⟩ := htail
  rw [hU,mul_add,mul_one,map_add,mul_left_comm,coeff_X_pow_mul',if_neg (by omega),
    add_zero,coeff_eulerTrunc_eq_full 1 3 N d (by decide) (by omega)]

theorem jacobiCubicIntegral : (eulerSeries 1 3 : PowerSeries ℤ) = signedTriangularZ := by
  rw [←diagAltDeriv_lhs,jacobi_triple_product,diagAltDeriv_rhs]

theorem jacobiCubicMod8 : JacobiCubicMod8 := by
  change A000521InnerMod8.F8^3 = signedTriangular8
  have hF : A000521InnerMod8.F8 = (eulerSeries 1 1 : PowerSeries (ZMod 8)) :=
    map_eulerSeries A000521InnerMod8.reduce8 1 1
  rw [hF,euler_pow (by decide : 0<1)]
  have he := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8))) jacobiCubicIntegral
  rw [map_eulerSeries] at he
  rw [he]
  classical
  ext n
  rw [coeff_map,signedTriangularZ,signedTriangular8,coeff_mk,coeff_mk]
  by_cases hn : ∃ k, tri k = n
  · simp [hn]
  · simp [hn]

end A000521TriangularConclude

namespace A000521FourSquaresConclude
open PowerSeries ArithmeticFunction Finset
open scoped sigma
open A000521GaussianIntPrimePowers A000521NormHalving
open A000521Mod32Denominator

theorem sigma_one_two_mul_sub {e u : ℕ} (hu : Odd u) :
    σ 1 (2 * (2 ^ e * u)) = σ 1 u + 2 * σ 1 (2 ^ e * u) := by
  have hc := Nat.coprime_two_left.mpr hu
  have h2 : 2 * (2 ^ e * u) = 2 ^ (e + 1) * u := by rw [pow_succ', mul_assoc]
  rw [h2, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (e + 1)),
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom (k : ℕ) :
      (∑ i ∈ range (k + 1), (2 : ℕ) ^ i) = 1 + 2 * ∑ i ∈ range k, (2 : ℕ) ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ _ (k+1)]
      conv_rhs => rw [Finset.sum_range_succ _ k]
      rw [ih, pow_succ]
      ring
  rw [hgeom (e+1)]
  ring

theorem twenty_four_mul_chi4Sum_eq_sigma_one {u : ℕ} (hu : Odd u) :
    (24 : ZMod 32) * (chi4SumInt u : ZMod 32) = 24 * (σ 1 u : ZMod 32) := by
  rw [chi4SumInt, Int.cast_sum, Finset.mul_sum, sigma_one_apply, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdo : Odd d := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    exact (Nat.odd_mul.mp (hk ▸ hu)).1
  have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨k,hk⟩ := hdo; omega
  have h96 : (24 : ZMod 32) * 4 = 0 := by decide
  have hcast : (d : ZMod 32) = 4 * (↑(d / 4) : ZMod 32) + ↑(d % 4) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ZMod 32)) (show d = 4 * (d / 4) + d % 4 by omega)
  rcases hmod with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, hcast, h]
    push_cast
    rw [mul_add, ← mul_assoc, h96, zero_mul, zero_add]
  · rw [ZMod.χ₄_nat_three_mod_four h, hcast, h]
    push_cast
    rw [mul_add, ← mul_assoc, h96, zero_mul, zero_add]
    decide

private def W : R32 :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ n.sqrt ^ 2 = n then 1 else 0

private theorem theta3_eq : theta3 = 1 + 2 * W := by
  ext n
  rw [theta3, PowerSeries.coeff_mk, map_add,
    show (2 : R32) = C (2 : ZMod 32) from (map_natCast C 2).symm, PowerSeries.coeff_C_mul,
    W, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hs : n.sqrt ^ 2 = n <;> simp [hn, hs]

private theorem theta4_eq_rescale : theta4 = rescale (-1 : ZMod 32) theta3 := by
  ext n
  rw [PowerSeries.coeff_rescale, theta4, theta3, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hs : n.sqrt ^ 2 = n
    · simp only [hn, hs, if_false, if_true]
      have hpar : n % 2 = n.sqrt % 2 := by
        calc
          n % 2 = n.sqrt ^ 2 % 2 := congrArg (· % 2) hs.symm
          _ = n.sqrt % 2 := by
            rw [pow_two, Nat.mul_mod]
            have h := Nat.mod_lt n.sqrt (by decide : 0 < 2)
            interval_cases (n.sqrt % 2) <;> decide
      have hneg : (-1 : ZMod 32)^n = (-1 : ZMod 32)^n.sqrt := by
        have hred (k : ℕ) : (-1 : ZMod 32)^k = (-1 : ZMod 32)^(k % 2) := by
          conv_lhs => rw [show k = 2 * (k / 2) + k % 2 by omega, pow_add, pow_mul,
            show (-1 : ZMod 32)^2 = 1 by decide, one_pow, one_mul]
        rw [hred n, hred n.sqrt, hpar]
      rw [hneg, mul_comm]
    · simp [hn, hs]

private def roots (n : ℕ) : Finset ℤ :=
  if n.sqrt ^ 2 = n then { (n.sqrt : ℤ), -(n.sqrt : ℤ) } else ∅

private theorem mem_roots {a : ℤ} {n : ℕ} :
    a ∈ roots n ↔ a ^ 2 = (n : ℤ) := by
  have hsq : (a.natAbs : ℤ)^2 = a^2 := by
    exact (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)
  constructor
  · intro hm
    simp only [roots] at hm
    split at hm
    · rename_i h
      simp only [mem_insert, mem_singleton] at hm
      have hz : (n.sqrt : ℤ)^2 = (n : ℤ) := by exact_mod_cast h
      rcases hm with rfl | rfl
      · exact hz
      · simpa only [neg_sq] using hz
    · simp at hm
  · intro h
    have hh : a.natAbs ^ 2 = n := by exact_mod_cast (hsq.trans h)
    have hrt : n.sqrt = a.natAbs := by rw [← hh, Nat.sqrt_eq']
    rw [roots, if_pos (by rw [hrt, hh]), mem_insert, mem_singleton, hrt]
    exact Int.natAbs_eq_iff.mp rfl

private theorem roots_card (n : ℕ) : ((roots n).card : ZMod 32) = coeff n theta3 := by
  rw [theta3, PowerSeries.coeff_mk, roots]
  by_cases hn : n = 0
  · subst n; decide
  · by_cases hs : n.sqrt ^ 2 = n
    · have hpos : 0 < n.sqrt := Nat.pos_of_ne_zero (fun h => hn (by simpa [h] using hs.symm))
      have hneq : (n.sqrt : ℤ) ≠ -(n.sqrt : ℤ) := by omega
      simp [hn, hs, hneq, Finset.card_insert_of_notMem]
    · simp [hn, hs]

private def normIndex (z : GaussianInt) : ℕ × ℕ := (z.re.natAbs^2,z.im.natAbs^2)

private theorem abs_sq (x : ℤ) : (x.natAbs : ℤ)^2 = x^2 := by
  exact (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)

private theorem coeff_theta3_sq (n : ℕ) :
    coeff n (theta3 ^ 2) = ((normRepSet n).card : ZMod 32) := by
  classical
  have hm : Set.MapsTo normIndex (↑(normRepSet n)) (↑(Finset.HasAntidiagonal.antidiagonal n)) := by
    intro z hz
    have hh := (mem_normRepSet.mp (Finset.mem_coe.mp hz))
    apply Finset.mem_coe.mpr
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = n
    exact_mod_cast (show (z.re.natAbs : ℤ)^2 + (z.im.natAbs : ℤ)^2 = (n : ℤ) by
      rw [abs_sq, abs_sq, ← norm_eq_sq_add_sq, hh])
  have hf (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
      ((normRepSet n).filter (fun z => normIndex z = p)).card =
        (roots p.1 ×ˢ roots p.2).card := by
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    apply Finset.card_bij (fun z _ => (z.re,z.im))
    · intro z hz
      have hi := (Finset.mem_filter.mp hz).2
      have hr := congrArg Prod.fst hi
      have ht := congrArg Prod.snd hi
      refine Finset.mem_product.mpr ⟨mem_roots.mpr ?_,mem_roots.mpr ?_⟩
      · change z.re.natAbs ^ 2 = p.1 at hr
        rw [← abs_sq]; exact_mod_cast hr
      · change z.im.natAbs ^ 2 = p.2 at ht
        rw [← abs_sq]; exact_mod_cast ht
    · intro a _ b _ hab
      ext
      · exact congrArg Prod.fst hab
      · exact congrArg Prod.snd hab
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      have ha' := mem_roots.mp ha
      have hb' := mem_roots.mp hb
      refine ⟨(⟨a,b⟩ : GaussianInt),Finset.mem_filter.mpr ⟨mem_normRepSet.mpr ?_,?_⟩,rfl⟩
      · rw [norm_eq_sq_add_sq]
        change a^2 + b^2 = (n : ℤ)
        rw [ha',hb']
        exact_mod_cast hp'
      · apply Prod.ext
        · change a.natAbs^2 = p.1
          exact_mod_cast ((abs_sq a).trans ha')
        · change b.natAbs^2 = p.2
          exact_mod_cast ((abs_sq b).trans hb')
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum, pow_two, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hf p hp, Finset.card_product, Nat.cast_mul, roots_card, roots_card]

end A000521FourSquaresConclude

namespace A000521FourSquaresConclude
open PowerSeries ArithmeticFunction Finset
open scoped sigma
open A000521GaussianIntPrimePowers A000521NormHalving
open A000521Mod32Denominator

private def red2 : ZMod 32 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 32) _

private theorem scale16 (P : R32) :
    16 * P^4 = 16 * expand 4 (by decide) P := by
  let Q := PowerSeries.map red2 P
  have hf : iterateFrobenius (ZMod 2) 2 2 = RingHom.id _ := by
    ext x
    exact (by decide : ∀ a : ZMod 2, a ^ 4 = a) x
  have hq : Q^4 = expand 4 (by decide) Q := by
    have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) Q 2
    rw [hf, MvPowerSeries.map_id, RingHom.id_apply] at h
    exact h.symm
  have hh : PowerSeries.map red2 (P^4) =
      PowerSeries.map red2 (expand 4 (by decide) P) := by
    rw [map_pow, map_expand]
    exact hq
  ext n
  have hc := congrArg (coeff n) hh
  rw [coeff_map, coeff_map] at hc
  change coeff n (C (16 : ZMod 32) * P^4) =
    coeff n (C (16 : ZMod 32) * expand 4 (by decide) P)
  rw [coeff_C_mul, coeff_C_mul]
  have lift : ∀ a b : ZMod 32, red2 a = red2 b → 16 * a = 16 * b := by decide
  exact lift _ _ hc

private theorem coeff_W_even_expand (m : ℕ) :
    coeff (2*m) (expand 4 (by decide) W) = coeff (2*m) W := by
  simp only [coeff_expand, W, coeff_mk]
  by_cases hs : (2*m).sqrt^2 = 2*m
  · have ht : (2*m).sqrt % 2 = 0 := by
      have hh := congrArg (· % 2) hs
      rw [pow_two, Nat.mul_mod] at hh
      have hb := Nat.mod_lt (2*m).sqrt (by decide : 0 < 2)
      interval_cases ((2*m).sqrt % 2) <;> omega
    let r := (2*m).sqrt / 2
    have hr : (2*m).sqrt = 2*r := by dsimp [r]; omega
    have he : 2*m = 4*r^2 := by rw [← hs, hr]; ring
    have hd : 4 ∣ 2*m := ⟨r^2,he⟩
    rw [if_pos hd, he, Nat.mul_div_cancel_left _ (by decide), Nat.sqrt_eq']
    by_cases hz : r = 0
    · simp [hz]
    · have hp : 0 < r^2 := by positivity
      have hp4 : 0 < 4*r^2 := by positivity
      have hs4 : (4*r^2).sqrt^2 = 4*r^2 := by
        rw [show 4*r^2 = (2*r)^2 by ring, Nat.sqrt_eq']
      simp [hp4.ne', hs4, hz]
  · conv_rhs => rw [if_neg (fun h => hs h.2)]
    split
    · rename_i hd
      apply if_neg
      intro hk
      apply hs
      have h := Nat.mul_div_cancel' hd
      have he : 2*m = (2 * (2*m/4).sqrt)^2 := by
        calc
          2*m = 4 * (2*m/4) := h.symm
          _ = 4 * ((2*m/4).sqrt^2) := by rw [hk.2]
          _ = _ := by ring
      rw [he, Nat.sqrt_eq']
    · rfl

theorem coeff_theta4_pow4_even {m : ℕ} (hm : 0 < m) :
    coeff (2*m) (theta4^4) = 6 * ((normRepSet (2*m)).card : ZMod 32) := by
  have hpow : theta3^4 = 6 * theta3^2 - 5 +
      (16 * expand 4 (by decide) W - 16 * W) := by
    have h32 : (32 : R32) = 0 := by
      change C (32 : ZMod 32) = 0
      rw [show (32 : ZMod 32) = 0 by decide, _root_.map_zero]
    rw [← scale16, theta3_eq]
    calc
      (1+2*W)^4 = 6*(1+2*W)^2 - 5 + (16*W^4-16*W) + 32*W^3 := by ring
      _ = _ := by rw [h32,zero_mul,add_zero]
  rw [theta4_eq_rescale, ← map_pow, coeff_rescale, pow_mul,
    show (-1 : ZMod 32)^2 = 1 by decide, one_pow, one_mul, hpow]
  have hn : 2*m ≠ 0 := by omega
  change coeff (2*m) (C (6 : ZMod 32) * theta3^2 - C 5 +
    (C 16 * expand 4 (by decide) W - C 16 * W)) = _
  rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_W_even_expand, sub_self, add_zero, coeff_C, if_neg hn, sub_zero, coeff_theta3_sq]

end A000521FourSquaresConclude

namespace A000521FourSquaresConclude
open PowerSeries ArithmeticFunction Finset
open scoped sigma
open A000521GaussianIntPrimePowers A000521NormHalving
open A000521Mod32Denominator
open A000521Mod32LogDerivative (A FourSquaresMod32)

private theorem sigma_odd_part (e : ℕ) {u : ℕ} (hu : Odd u) :
    (σ 1 (2^e*u) : ZMod 32) -
      2 * (if 2 ∣ 2^e*u then (σ 1 ((2^e*u)/2) : ZMod 32) else 0) = (σ 1 u : ZMod 32) := by
  cases e with
  | zero =>
    have hh := Nat.odd_iff.mp hu
    have hu₂ : ¬ 2 ∣ u := by omega
    simp [hu₂]
  | succ e =>
    have he : 2^(e+1)*u = 2*(2^e*u) := by rw [pow_succ', mul_assoc]
    rw [he, if_pos (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide),
      sigma_one_two_mul_sub hu, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem fourSquaresMod32 : FourSquaresMod32 := by
  unfold FourSquaresMod32
  ext m
  rw [A000521Mod32Denominator.evenPart, PowerSeries.coeff_mk]
  change coeff (2*m) (theta4^4) =
    coeff m (1 + C (24 : ZMod 32) * (A - C 2 * expand 2 (by decide) A))
  rw [map_add, coeff_C_mul, map_sub, coeff_C_mul, coeff_expand, coeff_one]
  by_cases hm : m = 0
  · subst m
    have hz : coeff 0 (theta4^4) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [theta4]
    simp [A, ArithmeticFunction.sigma_apply, hz]
  · rw [if_neg hm, zero_add, coeff_theta4_pow4_even (Nat.pos_of_ne_zero hm)]
    obtain ⟨e,u,he,hu,hcount⟩ := normRepSet_card_two_mul_eq_chi4_odd_part
      (Nat.pos_of_ne_zero hm)
    have hc := congrArg (fun z : ℤ => (z : ZMod 32)) hcount
    push_cast at hc
    rw [hc]
    have hcc (a : ZMod 32) : 6*(4*a) = 24*a := by ring
    rw [hcc, twenty_four_mul_chi4Sum_eq_sigma_one hu]
    simp only [A, coeff_mk]
    rw [he, sigma_odd_part e hu]

end A000521FourSquaresConclude

namespace A000521OddEighthAssembly
open PowerSeries

theorem coeff_odd_eighth_mod32_unconditional {s : ℕ} (hs : Odd s) :
    coeff (s ^ 8 + 1) (PowerSeries.map (Int.castRingHom (ZMod 32)) A000521Mod32.qj) = 20 := by
  have hg := A000521GaussFromJTP.gaussMod32
  have h12 := A000521TwoSquareCount.G_odd_eighth_eq12_of_two_square_formula
    hg A000521ThetaDuplication.thetaDuplicationMod8
    A000521TriangularConclude.triangularProductMod8
    A000521TriangularConclude.jacobiCubicMod8 hs
    (A000521TwoSquaresComplete.jacobiTwoSquaresFormula hs)
  exact coeff_odd_eighth_mod32 hg A000521FourSquaresConclude.fourSquaresMod32
    A000521TriangularConclude.jacobiMod2 hs h12

theorem no_perfect_power_odd_eighth_exists {s : ℕ} (hs : Odd s) :
    ¬ ∃ (y : ℤ) (k : ℕ), 2 ≤ k ∧ coeff (s ^ 8 + 1) A000521Mod32.qj = y ^ k := by
  rintro ⟨y,k,hk,he⟩
  have h := coeff_odd_eighth_mod32_unconditional hs
  rw [coeff_map] at h
  have hmod : coeff (s ^ 8 + 1) A000521Mod32.qj % 32 = 20 :=
    (ZMod.intCast_eq_intCast_iff' _ 20 32).mp h
  exact OMA.A000521PerfectPowers.not_pow_of_mod32_eq_twenty hmod y k hk he

/-- No Fourier coefficient indexed by an odd eighth power is a perfect power. -/
theorem no_perfect_power_odd_eighth_unconditional
    {s : ℕ} (hs : Odd s) {y : ℤ} {k : ℕ} (hk : 2 ≤ k) :
    coeff (s ^ 8 + 1) A000521Mod32.qj ≠ y ^ k :=
  fun he => no_perfect_power_odd_eighth_exists hs ⟨y,k,hk,he⟩

end A000521OddEighthAssembly

#print axioms A000521FourSquaresConclude.fourSquaresMod32
#print axioms A000521OddEighthAssembly.coeff_odd_eighth_mod32_unconditional
#print axioms A000521OddEighthAssembly.no_perfect_power_odd_eighth_unconditional

namespace A000521TriangularConclude

theorem eulerSeries_one_one_eq_pentagonalSeries
    (B : Type*) [CommRing B] :
    (eulerSeries 1 1 : PowerSeries B) = PowerSeries.pentagonalSeries B := by
  ext n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq B n)
  let N := max n (s.sup id + 1)
  have hn : n ≤ N := le_max_left _ _
  have hsub : s ⊆ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    have h : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact (Nat.lt_succ_of_le h).trans_le (le_max_right _ _)
  rw [← coeff_eulerTrunc_eq_full 1 1 N n (by decide) hn]
  simpa [eulerTrunc] using hs (Finset.range N) hsub

end A000521TriangularConclude

#print axioms A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries

namespace A000521FiveDissection
open PowerSeries A000521TriangularConclude A000521TwoSquareCount

noncomputable def mod5Part (r : ℕ) (S : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n % 5 = r then coeff n S else 0

private def Supported (r : ℕ) (S : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n % 5 ≠ r → coeff n S = 0

private theorem supported_part (r : ℕ) (S : PowerSeries ℤ) :
    Supported r (mod5Part r S) := by
  intro n hn
  simp [mod5Part, hn]

private theorem supported_mul {a b : ℕ} {S T : PowerSeries ℤ}
    (hS : Supported a S) (hT : Supported b T) : Supported ((a+b)%5) (S*T) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 % 5 = a
  · have hj : ij.2 % 5 ≠ b := by
      intro hj
      apply hn
      rw [← hh, Nat.add_mod, hi, hj]
    rw [hT _ hj, mul_zero]
  · rw [hS _ hi, zero_mul]

private theorem part_of_supported {a : ℕ} {S : PowerSeries ℤ} (h : Supported a S)
    (r : ℕ) : mod5Part r S = if a = r then S else 0 := by
  ext n
  by_cases har : a = r
  · subst r
    by_cases hn : n % 5 = a
    · simp [mod5Part, hn]
    · simp [mod5Part, hn, h _ hn]
  · by_cases hn : n % 5 = r
    · simp [mod5Part, hn, har, h n (by omega)]
    · simp [mod5Part, hn, har]

private theorem part_add (r : ℕ) (S T : PowerSeries ℤ) :
    mod5Part r (S+T) = mod5Part r S + mod5Part r T := by
  ext n
  by_cases hn : n%5 = r <;> simp [mod5Part, hn]

private theorem part_nat_mul (r k : ℕ) (S : PowerSeries ℤ) :
    mod5Part r ((k : PowerSeries ℤ)*S) = (k : PowerSeries ℤ)*mod5Part r S := by
  rw [show (k : PowerSeries ℤ) = C (k : ℤ) by simp]
  ext n
  simp only [mod5Part, coeff_mk, coeff_C_mul]
  split <;> simp_all

noncomputable abbrev F : PowerSeries ℤ := pentagonalSeries ℤ
noncomputable abbrev F₀ := mod5Part 0 F
noncomputable abbrev F₁ := mod5Part 1 F
noncomputable abbrev F₂ := mod5Part 2 F

private theorem pentagonal_residue (k : ℤ) :
    ((pentagonal k % 5 = 0 ∨ pentagonal k % 5 = 1 ∨ pentagonal k % 5 = 2) ∧
      (pentagonal k % 5 = 1 ↔ k % 5 = 1)) := by
  have h := congrArg (fun x : ℤ => (x : ZMod 5)) (two_mul_natCast_pentagonal k)
  push_cast at h
  have hc : ∀ x y : ZMod 5, 2*y = x*(3*x-1) →
      (y = 0 ∨ y = 1 ∨ y = 2) ∧ (y = 1 ↔ x = 1) := by decide
  obtain ⟨hl,hr⟩ := hc _ _ h
  have h0 (r : ℕ) (hr : r < 5) : (pentagonal k : ZMod 5) = (r : ZMod 5) ↔
      pentagonal k % 5 = r := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have h1 : (k : ZMod 5) = 1 ↔ k % 5 = 1 := by
    simpa using ZMod.intCast_eq_intCast_iff' k 1 5
  exact ⟨hl.imp (h0 0 (by decide)).mp
    (Or.imp (h0 1 (by decide)).mp (h0 2 (by decide)).mp),
    (h0 1 (by decide)).symm.trans (hr.trans h1)⟩

private theorem euler_dissection : F = F₀ + F₁ + F₂ := by
  ext n
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨j,rfl⟩ := h
    rcases (pentagonal_residue j).1 with h | h | h <;> simp [mod5Part, h]
  · simp [mod5Part, coeff_pentagonalSeries_eq_zero ℤ h]

private theorem pentagonal_affine (j : ℤ) :
    pentagonal (5*j+1) = 25 * pentagonal (-j) + 1 := by
  have h₁ := two_mul_natCast_pentagonal (5*j+1)
  have h₂ := two_mul_natCast_pentagonal (-j)
  have h : (pentagonal (5*j+1) : ℤ) = 25 * (pentagonal (-j) : ℤ) + 1 := by
    nlinarith
  exact_mod_cast h

private theorem sign_affine (j : ℤ) :
    ((5*j+1).negOnePow : ℤ) = -((-j).negOnePow : ℤ) := by
  rw [show 5*j+1 = 2*(2*j)+j+1 by ring, Int.negOnePow_succ, Int.negOnePow_add,
    Int.negOnePow_two_mul, one_mul, Int.negOnePow_neg]
  rfl

theorem first_part_eq :
    F₁ = -(X : PowerSeries ℤ) * expand 25 (by decide) F := by
  ext n
  cases n with
  | zero => simp [mod5Part, neg_mul]
  | succ n =>
    change coeff (n+1) (mod5Part 1 F) = coeff (n+1) (-(X : PowerSeries ℤ) * expand 25 (by decide) F)
    rw [mod5Part, coeff_mk, neg_mul, map_neg, coeff_succ_X_mul]
    by_cases h : n+1 ∈ Set.range pentagonal
    · obtain ⟨k,hk⟩ := h
      by_cases hr : (n+1)%5 = 1
      · have hk' : k%5 = 1 := (pentagonal_residue k).2.mp (hk.symm ▸ hr)
        let j := k / 5
        have hj : k = 5*j+1 := by dsimp [j]; omega
        have hn : n = 25 * pentagonal (-j) := by rw [hj, pentagonal_affine] at hk; omega
        rw [if_pos hr, ← hk, coeff_pentagonalSeries_pentagonal, hn, coeff_expand_mul,
          coeff_pentagonalSeries_pentagonal, hj, sign_affine]
        simp
      · have hn : ¬ 25 ∣ n := by omega
        rw [if_neg hr, coeff_expand_of_not_dvd _ _ _ hn, neg_zero]
    · have hL : coeff (n+1) F = 0 := coeff_pentagonalSeries_eq_zero ℤ h
      change (if (n+1)%5 = 1 then coeff (n+1) F else 0) = _
      rw [hL, ite_self]
      symm
      rw [neg_eq_zero]
      by_cases hd : 25 ∣ n
      · obtain ⟨m,rfl⟩ := hd
        rw [coeff_expand_mul]
        apply coeff_pentagonalSeries_eq_zero
        rintro ⟨j,rfl⟩
        apply h
        exact ⟨5*(-j)+1, by rw [pentagonal_affine, neg_neg]⟩
      · exact coeff_expand_of_not_dvd _ _ _ hd

private theorem tri_not_two (j : ℕ) : tri j % 5 ≠ 2 := by
  have h : 2 * tri j = j*(j+1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have hc := congrArg (fun n : ℕ => (n : ZMod 5)) h
  push_cast at hc
  have ha : ∀ x y : ZMod 5, 2*y = x*(x+1) → y ≠ 2 := by decide
  intro hj
  apply ha _ _ hc
  exact (ZMod.natCast_eq_natCast_iff' _ 2 5).mpr (by simpa using hj)

private theorem cube_part_two_zero : mod5Part 2 (F^3) = 0 := by
  have hc : F^3 = signedTriangularZ := by
    change (pentagonalSeries ℤ)^3 = signedTriangularZ
    rw [← eulerSeries_one_one_eq_pentagonalSeries, euler_pow (by decide : 0 < 1),
      jacobiCubicIntegral]
  rw [hc]
  ext n
  by_cases h : n%5 = 2
  · have hn : ¬ ∃ j, tri j = n := by
      rintro ⟨j,rfl⟩
      exact tri_not_two j h
    simp [mod5Part, signedTriangularZ, h, hn]
  · simp [mod5Part, h]

private theorem cube_part_two :
    mod5Part 2 (F^3) = 3 * (F₀*(F₀*F₂+F₁^2)) := by
  have h000 : mod5Part 2 (F₀*F₀*F₀) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 0 F)) (supported_part 0 F)) 2
  have h001 : mod5Part 2 (F₀*F₀*F₁) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 0 F)) (supported_part 1 F)) 2
  have h002 : mod5Part 2 (F₀*F₀*F₂) = (F₀*F₀*F₂) := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 0 F)) (supported_part 2 F)) 2
  have h011 : mod5Part 2 (F₀*F₁*F₁) = (F₀*F₁*F₁) := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 1 F)) (supported_part 1 F)) 2
  have h012 : mod5Part 2 (F₀*F₁*F₂) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 1 F)) (supported_part 2 F)) 2
  have h022 : mod5Part 2 (F₀*F₂*F₂) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 0 F) (supported_part 2 F)) (supported_part 2 F)) 2
  have h111 : mod5Part 2 (F₁*F₁*F₁) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 1 F) (supported_part 1 F)) (supported_part 1 F)) 2
  have h112 : mod5Part 2 (F₁*F₁*F₂) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 1 F) (supported_part 1 F)) (supported_part 2 F)) 2
  have h122 : mod5Part 2 (F₁*F₂*F₂) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 1 F) (supported_part 2 F)) (supported_part 2 F)) 2
  have h222 : mod5Part 2 (F₂*F₂*F₂) = 0 := by
    simpa using part_of_supported (supported_mul (supported_mul
      (supported_part 2 F) (supported_part 2 F)) (supported_part 2 F)) 2
  have hh : F^3 = (F₀*F₀*F₀) +
      3 * (F₀*F₀*F₁) +
      3 * (F₀*F₀*F₂) +
      3 * (F₀*F₁*F₁) +
      6 * (F₀*F₁*F₂) +
      3 * (F₀*F₂*F₂) +
      (F₁*F₁*F₁) +
      3 * (F₁*F₁*F₂) +
      3 * (F₁*F₂*F₂) +
      (F₂*F₂*F₂) := by
    conv_lhs => rw [euler_dissection]
    ring
  rw [hh]
  simp only [part_add, show ∀ S : PowerSeries ℤ, mod5Part 2 (3*S) = 3*mod5Part 2 S from part_nat_mul 2 3,
    show ∀ S : PowerSeries ℤ, mod5Part 2 (6*S) = 6*mod5Part 2 S from part_nat_mul 2 6, h000, h001, h002, h011, h012, h022, h111, h112, h122, h222,
    add_zero, mul_zero]
  ring

theorem zero_part_mul_second_part :
    F₀ * F₂ = -F₁^2 := by
  have h := cube_part_two.symm.trans cube_part_two_zero
  have h3 : F₀*(F₀*F₂+F₁^2) = 0 := by
    have hn : (3 : PowerSeries ℤ) ≠ 0 := by
      intro hh
      have hc := congrArg constantCoeff hh
      rw [map_ofNat, map_zero] at hc
      exact (by decide : (3 : ℤ) ≠ 0) hc
    exact (mul_eq_zero.mp h).resolve_left hn
  have h0 : F₀ ≠ 0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    have hp : pentagonal 0 = 0 := by decide
    have hc : coeff 0 F = 1 := by
      rw [← hp, coeff_pentagonalSeries_pentagonal]
      simp
    simp [mod5Part, hc] at hh
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left h0)

#print axioms first_part_eq
#print axioms zero_part_mul_second_part
end A000521FiveDissection

namespace AasFive
open PowerSeries

noncomputable def project34 (S : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n % 5 = 3 ∨ n % 5 = 4 then coeff n S else 0

def Supported (r : ℕ) (S : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n % 5 ≠ r → coeff n S = 0

private theorem supAdd {r : ℕ} {A B : PowerSeries ℤ}
    (ha : Supported r A) (hb : Supported r B) : Supported r (A+B) := by
  intro n hn
  rw [map_add, ha _ hn, hb _ hn, add_zero]

private theorem supMul {r s : ℕ} {A B : PowerSeries ℤ}
    (ha : Supported r A) (hb : Supported s B) : Supported ((r+s)%5) (A*B) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 % 5 = r
  · have hj : ij.2 % 5 ≠ s := by
      intro hj
      apply hn
      rw [← he, Nat.add_mod, hi, hj]
    rw [hb _ hj, mul_zero]
  · rw [ha _ hi, zero_mul]

private theorem supConst {r : ℕ} {A : PowerSeries ℤ} (c : ℤ)
    (ha : Supported r A) : Supported r (C c * A) := by
  intro n hn
  rw [coeff_C_mul, ha _ hn, mul_zero]

private theorem projAdd (A B : PowerSeries ℤ) :
    project34 (A+B) = project34 A + project34 B := by
  ext n
  by_cases hn : n%5 = 3 ∨ n%5 = 4 <;> simp [project34, hn]

private theorem projConst (c : ℤ) (A : PowerSeries ℤ) :
    project34 (C c * A) = C c * project34 A := by
  ext n
  simp only [project34, coeff_mk, coeff_C_mul]
  split <;> simp_all

private theorem projYes {r : ℕ} {A : PowerSeries ℤ}
    (ha : Supported r A) (hr : r = 3 ∨ r = 4) : project34 A = A := by
  ext n
  by_cases hn : n%5 = 3 ∨ n%5 = 4
  · simp [project34, hn]
  · have hnr : n%5 ≠ r := fun h => hn (h.symm ▸ hr)
    simp [project34, hn, ha n hnr]

private theorem projNo {r : ℕ} {A : PowerSeries ℤ}
    (ha : Supported r A) (hr : ¬ (r = 3 ∨ r = 4)) : project34 A = 0 := by
  ext n
  by_cases hn : n%5 = 3 ∨ n%5 = 4
  · have hnr : n%5 ≠ r := fun h => hr (h ▸ hn)
    simp [project34, hn, ha n hnr]
  · simp [project34, hn]

theorem projected_sixth_exact {F F₀ F₁ F₂ : PowerSeries ℤ}
    (hF : F = F₀+F₁+F₂) (h₀ : Supported 0 F₀) (h₁ : Supported 1 F₁)
    (h₂ : Supported 2 F₂) (h02 : F₀*F₂ = -F₁^2) :
    project34 (F^6) = -10 * F₁^3 * (F^3 + 5*F₁^3) := by
  let A := F₀*F₀*F₀ + C 3*(F₁*F₂*F₂)
  let B := C 3*(F₀*F₀*F₁) + F₂*F₂*F₂
  let T := C (-5)*(F₁*F₁*F₁)
  have ha : Supported 0 A :=
    supAdd (supMul (supMul h₀ h₀) h₀) (supConst 3 (supMul (supMul h₁ h₂) h₂))
  have hb : Supported 1 B :=
    supAdd (supConst 3 (supMul (supMul h₀ h₀) h₁)) (supMul (supMul h₂ h₂) h₂)
  have ht : Supported 3 T := supConst (-5) (supMul (supMul h₁ h₁) h₁)
  have hc3 : C (3 : ℤ) = (3 : PowerSeries ℤ) := by simp
  have hc2 : C (2 : ℤ) = (2 : PowerSeries ℤ) := by simp
  have hc5 : C (-5 : ℤ) = (-5 : PowerSeries ℤ) := by simp
  have hc : F^3 = A+B+T := by
    rw [hF]
    dsimp [A,B,T]
    rw [hc3,hc5]
    linear_combination (3*F₀+6*F₁+3*F₂)*h02
  have hs : F^6 = A*A + C 2*(A*B) + B*B + C 2*(A*T) + C 2*(B*T) + T*T := by
    rw [show F^6 = (F^3)^2 by ring, hc, hc2]
    ring
  have hpAA := projNo (supMul ha ha) (by decide)
  have hpAB := projNo (supMul ha hb) (by decide)
  have hpBB := projNo (supMul hb hb) (by decide)
  have hpAT := projYes (supMul ha ht) (by decide)
  have hpBT := projYes (supMul hb ht) (by decide)
  have hpTT := projNo (supMul ht ht) (by decide)
  rw [hs]
  simp only [projAdd, projConst, hpAA,hpAB,hpBB,hpAT,hpBT,hpTT,
    mul_zero,add_zero,zero_add]
  rw [hc2]
  have hT : T = -5*F₁^3 := by
    dsimp [T]
    rw [hc5]
    ring
  rw [hc,hT]
  ring

noncomputable abbrev reduce25 := PowerSeries.map (Int.castRingHom (ZMod 25))

theorem projected_sixth_mod25 {F F₀ F₁ F₂ : PowerSeries ℤ}
    (hF : F = F₀+F₁+F₂) (h₀ : Supported 0 F₀) (h₁ : Supported 1 F₁)
    (h₂ : Supported 2 F₂) (h02 : F₀*F₂ = -F₁^2)
    (hshift : F₁ = -(X : PowerSeries ℤ) * expand 25 (by decide) F) :
    reduce25 (project34 (F^6)) =
      reduce25 (10 * X^3 * (expand 25 (by decide) F)^3 * F^3) := by
  have he : project34 (F^6) =
      10 * X^3 * (expand 25 (by decide) F)^3 * F^3 - 50 * F₁^6 := by
    rw [projected_sixth_exact hF h₀ h₁ h₂ h02, hshift]
    ring
  have hn : (50 : PowerSeries (ZMod 25)) = 0 := by
    rw [← show C (50 : ZMod 25) = (50 : PowerSeries (ZMod 25)) by exact map_ofNat _ _,
      show (50 : ZMod 25) = 0 by decide, map_zero]
  simp only [he, map_sub, map_mul, map_ofNat, hn, zero_mul, sub_zero]

#print axioms projected_sixth_exact
#print axioms projected_sixth_mod25
end AasFive

namespace AasFive
open PowerSeries

private theorem lift_ten {P Q : PowerSeries ℤ}
    (h : PowerSeries.map (Int.castRingHom (ZMod 5)) P =
      PowerSeries.map (Int.castRingHom (ZMod 5)) Q) :
    reduce25 (10*P) = reduce25 (10*Q) := by
  ext n
  have hh := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at hh
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (coeff n P) (coeff n Q) 5).mp hh
  have hten : (10 : PowerSeries ℤ) = C (10 : ℤ) := (map_ofNat _ _).symm
  rw [coeff_map, coeff_map, hten, coeff_C_mul, coeff_C_mul]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 25).mpr
  refine ⟨2*k, ?_⟩
  norm_num at hk ⊢
  linear_combination 10*hk

theorem reduce25_frob_cube (F : PowerSeries ℤ) :
    reduce25 (10 * X^3 * (expand 25 (by decide) F)^3 * F^3) =
      reduce25 (10 * X^3 * F^78) := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 5))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have idF : iterateFrobenius (ZMod 5) 5 2 = RingHom.id _ := by
    ext x
    exact ZMod.pow_card_pow x
  have h := MvPowerSeries.map_iterateFrobenius_expand 5 (by decide) (f F) 2
  rw [idF, MvPowerSeries.map_id] at h
  have he : expand 25 (by decide) (f F) = (f F)^25 := h
  rw [show 10 * X^3 * (expand 25 (by decide) F)^3 * F^3 =
    10 * (X^3 * (expand 25 (by decide) F)^3 * F^3) by ring,
    show 10 * X^3 * F^78 = 10 * (X^3 * F^78) by ring]
  apply lift_ten
  change f (X^3 * (expand 25 (by decide) F)^3 * F^3) = f (X^3 * F^78)
  have hh : f (expand 25 (by decide) F) = (f F)^25 := by
    dsimp [f] at he ⊢
    rw [map_expand]
    exact he
  simp only [map_mul, map_pow, hh]
  ring

#print axioms reduce25_frob_cube
end AasFive

namespace A000521FiveDissection
open PowerSeries AasFive

theorem projected_sixth_euler_exact :
    mod5Part 3 (F^6) + mod5Part 4 (F^6) = -10 * F₁^3 * (F^3 + 5*F₁^3) := by
  have hproj (S : PowerSeries ℤ) : mod5Part 3 S + mod5Part 4 S = project34 S := by
    ext n
    by_cases h3 : n%5 = 3
    · simp [mod5Part, project34, h3]
    · by_cases h4 : n%5 = 4 <;> simp [mod5Part, project34, h3, h4]
  rw [hproj]
  exact projected_sixth_exact euler_dissection
    (supported_part 0 F) (supported_part 1 F) (supported_part 2 F)
    zero_part_mul_second_part

theorem aas_four_two_mod25 :
    reduce25 (mod5Part 3 (F^6) + mod5Part 4 (F^6)) =
      reduce25 (10 * X^3 * (expand 25 (by decide) F)^3 * F^3) := by
  have h : mod5Part 3 (F^6) + mod5Part 4 (F^6) = project34 (F^6) := by
    rw [projected_sixth_euler_exact,
      projected_sixth_exact euler_dissection
        (supported_part 0 F) (supported_part 1 F) (supported_part 2 F)
        zero_part_mul_second_part]
  rw [h]
  exact projected_sixth_mod25 euler_dissection
    (supported_part 0 F) (supported_part 1 F) (supported_part 2 F)
    zero_part_mul_second_part first_part_eq

#print axioms projected_sixth_euler_exact
#print axioms aas_four_two_mod25
end A000521FiveDissection


namespace A000521FiveDissection
open PowerSeries AasFive

theorem aas_four_two_mod25_pow78 :
    reduce25 (mod5Part 3 (F^6) + mod5Part 4 (F^6)) =
      reduce25 (10 * X^3 * F^78) :=
  aas_four_two_mod25.trans (reduce25_frob_cube F)

#print axioms aas_four_two_mod25_pow78
end A000521FiveDissection

namespace AasFive
open PowerSeries

noncomputable def cubes25 : PowerSeries (ZMod 25) :=
  PowerSeries.mk fun n => (n : ZMod 25)^3

theorem one_sub_X_pow_five :
    (1 - (X : PowerSeries (ZMod 25)))^5 =
      (1 - X^5) * (1 - C 5 * cubes25) := by
  have hn : (25 : ZMod 25) = 0 := by decide
  rw [show (1 - (X : PowerSeries (ZMod 25)))^5 =
    1 - C 5 * X + C 10 * X^2 - C 10 * X^3 + C 5 * X^4 - X^5 by
      simp only [map_ofNat]; ring,
    show (1 - (X : PowerSeries (ZMod 25))^5) * (1 - C 5 * cubes25) =
    1 - C 5 * cubes25 - X^5 + C 5 * (cubes25 * X^5) by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  rw [show coeff n cubes25 = (n : ZMod 25)^3 by simp [cubes25]]
  by_cases h : n < 5
  · have hh : coeff n (cubes25 * X^5) = 0 := by
      rw [coeff_mul_X_pow', if_neg (by omega)]
    interval_cases n <;> simp [hh] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n-5, by omega⟩
    rw [coeff_mul_X_pow]
    simp only [cubes25, coeff_mk, Nat.cast_add, Nat.cast_ofNat]
    have hp : (5 : ZMod 25) * ((k : ZMod 25) + 5)^3 = 5 * (k : ZMod 25)^3 := by
      linear_combination ((3:ZMod 25)*(k:ZMod 25)^2 + 15*(k:ZMod 25) + 25) * hn
    simp [show k+5 ≠ 1 by omega, show k+5 ≠ 2 by omega,
      show k+5 ≠ 3 by omega, show k+5 ≠ 4 by omega, hp]
    ring

theorem euler_factor_mod25 (d : ℕ) (hd : d ≠ 0) :
    (1 - (X : PowerSeries (ZMod 25))^d)^5 =
      (1 - X^(5*d)) * (1 - C 5 * expand d hd cubes25) := by
  simpa only [map_mul, map_pow, map_sub, map_one, expand_X, expand_C, ← pow_mul, Nat.mul_comm d 5]
    using congrArg (expand d hd) one_sub_X_pow_five

#print axioms euler_factor_mod25
end AasFive


namespace A000521TriangularConclude
open PowerSeries Finset AasFive

private noncomputable def L (N : ℕ) : PowerSeries (ZMod 25) :=
  ∑ i ∈ range N, expand (i+1) (by omega) cubes25

private theorem coeff_L (N n : ℕ) (hn : n ≤ N) :
    coeff n (L N) = coeff n (A000521Mod32.S (ZMod 25)) := by
  classical
  simp only [L, map_sum, coeff_expand, cubes25, coeff_mk, A000521Mod32.S]
  by_cases h : n = 0
  · subst n
    simp
  rw [if_neg h, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp only [Nat.cast_pow, ← Nat.sum_div_divisors n (fun d => (d : ZMod 25)^3)]
  rw [← sum_filter]
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    rw [mem_filter, mem_range] at hi
    exact Nat.mem_divisors.mpr ⟨hi.2,h⟩
  · intro i _ j _ e
    omega
  · intro d hd
    refine ⟨d-1, ?_, by have := Nat.pos_of_mem_divisors hd; omega⟩
    have he := Nat.mem_divisors.mp hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdn := Nat.le_of_dvd (Nat.pos_of_ne_zero h) he.1
    have deq : d-1+1=d := by omega
    simpa [mem_filter, mem_range, deq, he.1] using (show d-1 < N by omega)
  · intros
    rfl

private theorem prod_one_sub_five (I : Finset ℕ) (P : ℕ → PowerSeries (ZMod 25)) :
    (∏ i ∈ I, (1 - C 5 * P i)) = 1 - C 5 * ∑ i ∈ I, P i := by
  classical
  have hc : (C (5 : ZMod 25) : PowerSeries (ZMod 25))^2 = 0 := by
    rw [← map_pow, show (5 : ZMod 25)^2 = 0 by decide, map_zero]
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination (P i * ∑ j ∈ I, P j) * hc

private theorem trunc_five (N : ℕ) :
    (eulerTrunc 1 5 N : PowerSeries (ZMod 25)) =
      eulerTrunc 5 1 N * (1 - C 5 * L N) := by
  unfold eulerTrunc L
  simp only [mul_one, pow_one]
  rw [← prod_one_sub_five, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [euler_factor_mod25 (i+1) (by omega), Nat.mul_comm 5 (i+1)]

private theorem expand_five_euler {B : Type*} [CommRing B] :
    expand 5 (by decide) (eulerSeries 1 1 : PowerSeries B) = eulerSeries 5 1 := by
  have h (N : ℕ) : expand 5 (by decide) (eulerTrunc 1 1 N : PowerSeries B) =
      eulerTrunc 5 1 N := by
    unfold eulerTrunc
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    simp [map_pow, map_sub, ← pow_mul, Nat.mul_comm]
  ext n
  rw [← coeff_eulerTrunc_eq_full 5 1 n n (by decide) le_rfl, ← h n, coeff_expand, coeff_expand]
  by_cases hn : 5 ∣ n
  · rw [if_pos hn, if_pos hn, coeff_eulerTrunc_eq_full 1 1 n (n/5) (by decide) (by omega)]
  · simp [hn]

theorem euler_fifth_mod25 :
    (eulerSeries 1 1 : PowerSeries (ZMod 25))^5 =
      expand 5 (by decide) (eulerSeries 1 1) * (1 - C 5 * A000521Mod32.S (ZMod 25)) := by
  rw [euler_pow (by decide : 0 < 1), expand_five_euler]
  ext n
  rw [← coeff_eulerTrunc_eq_full 1 5 n n (by decide) le_rfl, trunc_five, coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have hi := HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_eulerTrunc_eq_full 5 1 n ij.1 (by decide) (by omega)]
  simp only [map_sub, coeff_C_mul, coeff_L n ij.2 (by omega : ij.2 ≤ n)]

theorem denom_eq_pentagonalSeries_pow_mod25_bridge :
    A000521Mod32.D = (pentagonalSeries ℤ)^24 := by
  rw [← eulerSeries_one_one_eq_pentagonalSeries, euler_pow (by decide : 0 < 1)]
  ext n
  simp [A000521Mod32.D, eulerSeries, eulerTrunc]

#print axioms euler_fifth_mod25
end A000521TriangularConclude

namespace AasFive
open PowerSeries

noncomputable def proj34 {R : Type*} [CommRing R] (P : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if n % 5 = 3 ∨ n % 5 = 4 then coeff n P else 0

theorem proj34_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : PowerSeries R) :
    proj34 (PowerSeries.map f P) = PowerSeries.map f (proj34 P) := by
  ext n
  by_cases hn : n % 5 = 3 ∨ n % 5 = 4 <;> simp [proj34, hn, coeff_map]

theorem proj34_mul_expand5 {R : Type*} [CommRing R] (P H : PowerSeries R) :
    proj34 (P * expand 5 (by decide) H) = proj34 P * expand 5 (by decide) H := by
  ext n
  simp only [proj34, coeff_mk, coeff_mul]
  have h (i j : ℕ) (hij : i+j=n) (hj : 5 ∣ j) : i % 5 = n % 5 := by omega
  by_cases hn : n % 5 = 3 ∨ n % 5 = 4
  · rw [if_pos hn]
    apply Finset.sum_congr rfl
    intro ij hij
    by_cases hj : 5 ∣ ij.2
    · have hp := h _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hij) hj
      simp [hp, hn]
    · rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero, mul_zero]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    by_cases hj : 5 ∣ ij.2
    · have hp := h _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hij) hj
      simp [hp, hn]
    · rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero]

theorem expand5_eq_pow_mod5 (F : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod 5)) (expand 5 (by decide) F) =
      (PowerSeries.map (Int.castRingHom (ZMod 5)) F)^5 := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 5))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have idF : frobenius (ZMod 5) 5 = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  have h := MvPowerSeries.map_frobenius_expand 5 (by decide) (f := f F)
  rw [idF, MvPowerSeries.map_id] at h
  rw [map_expand]
  exact h

theorem aas_four_three_of_eta {Q F : PowerSeries ℤ} (hF : constantCoeff F = 1)
    (heta : reduce25 (Q * (expand 5 (by decide) F)^6) = reduce25 (F^6))
    (h42 : reduce25 (project34 (F^6)) = reduce25 (10 * X^3 * F^78)) :
    reduce25 (project34 Q) = reduce25 (10 * X^3 * F^48) := by
  let H := expand 5 (by decide) F
  have hproj (P : PowerSeries ℤ) : proj34 P = project34 P := rfl
  change reduce25 (Q * H^6) = _ at heta
  have hm : project34 (Q * H^6) = project34 Q * H^6 := by
    dsimp [H]
    rw [← map_pow, ← hproj, ← hproj, proj34_mul_expand5]
  have hleft := congrArg proj34 heta
  rw [proj34_map, proj34_map, hproj, hproj, hm, h42, map_mul, map_pow] at hleft
  have he : reduce25 (10 * X^3 * F^48 * H^6) = reduce25 (10 * X^3 * F^78) := by
    rw [show 10 * X^3 * F^48 * H^6 = 10 * (X^3 * F^48 * H^6) by ring,
      show 10 * X^3 * F^78 = 10 * (X^3 * F^78) by ring]
    apply lift_ten
    simp only [H, map_mul, map_pow, expand5_eq_pow_mod5]
    ring
  rw [map_mul, map_pow] at he
  have hu : IsUnit (reduce25 H) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff, coeff_map]
    simp [H, coeff_zero_eq_constantCoeff, hF]
  exact (hu.pow 6).mul_right_cancel (hleft.trans he.symm)

#print axioms aas_four_three_of_eta
end AasFive


namespace A000521FiveDissection
open PowerSeries AasFive

theorem aas_four_three_of_qj_eta
    (heta : reduce25 (A000521Mod32.qj * (expand 5 (by decide) F)^6) =
      reduce25 (F^6)) :
    reduce25 (project34 A000521Mod32.qj) = reduce25 (10 * X^3 * F^48) := by
  apply aas_four_three_of_eta
  · rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (pentagonalSeries ℤ) = 1
    rw [← A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries]
    simp [A000521TriangularConclude.eulerSeries, A000521TriangularConclude.eulerTrunc]
  · exact heta
  · have h : mod5Part 3 (F^6) + mod5Part 4 (F^6) = project34 (F^6) := by
      rw [projected_sixth_euler_exact,
        projected_sixth_exact euler_dissection
          (supported_part 0 F) (supported_part 1 F) (supported_part 2 F)
          zero_part_mul_second_part]
    rw [← h]
    exact aas_four_two_mod25_pow78

#print axioms aas_four_three_of_qj_eta
end A000521FiveDissection

namespace A000521FiveDissection
open PowerSeries AasFive

theorem aas_four_one_mul :
    reduce25 (A000521Mod32.qj * (expand 5 (by decide) F)^6) =
      reduce25 (F^6) := by
  let f := reduce25 F
  let H := reduce25 (expand 5 (by decide) F)
  let S := A000521Mod32.S (ZMod 25)
  let c : PowerSeries (ZMod 25) := C 5
  have hf : f = A000521TriangularConclude.eulerSeries 1 1 := by
    change reduce25 (pentagonalSeries ℤ) = _
    rw [← A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries,
      A000521TriangularConclude.map_eulerSeries]
  have h5 : f^5 = H * (1 - c*S) := by
    have hH : H = expand 5 (by decide) f := PowerSeries.map_expand _ _ _ _
    rw [hH, hf]
    exact A000521TriangularConclude.euler_fifth_mod25
  have hc : c^2 = 0 := by
    dsimp [c]
    rw [← map_pow, show (5 : ZMod 25)^2 = 0 by decide, map_zero]
  have hE : reduce25 A000521Mod32.E4 = 1 - C 10 * S := by
    ext n
    rw [coeff_map, A000521Mod32.E4, coeff_mk, map_sub, coeff_one, coeff_C_mul]
    dsimp [S, A000521Mod32.S]
    rw [coeff_mk]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, show (240 : ZMod 25) = -10 by decide]
  have hc10 : (C (10 : ZMod 25) : PowerSeries (ZMod 25)) = 2*c := by
    dsimp [c]
    rw [← map_ofNat (C (R := ZMod 25)) 2, ← map_mul]
    exact congrArg C (show (10 : ZMod 25) = 2 * 5 by decide)
  have hbin (a b : PowerSeries (ZMod 25)) (hab : a^2 = 0) :
      (1-a*b)^6 = (1-2*a*b)^3 := by
    linear_combination (3*b^2 - 12*a*b^3 + 15*a^2*b^4 - 6*a^3*b^5 + a^4*b^6) * hab
  have h30 : f^30 = H^6 * (reduce25 A000521Mod32.E4)^3 := by
    rw [show f^30 = (f^5)^6 by ring, h5, hE, hc10, mul_pow]
    exact congrArg (H^6 * ·) (hbin c S hc)
  have hD : A000521Mod32.D = F^24 :=
    A000521TriangularConclude.denom_eq_pentagonalSeries_pow_mod25_bridge
  have hF0 : constantCoeff F = 1 := by
    change constantCoeff (pentagonalSeries ℤ) = 1
    rw [← A000521TriangularConclude.eulerSeries_one_one_eq_pentagonalSeries,
      ← coeff_zero_eq_constantCoeff]
    simp [A000521TriangularConclude.eulerSeries, A000521TriangularConclude.eulerTrunc]
  have huF : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [hF0]; exact isUnit_one)
  have hu : IsUnit f := huF.map reduce25
  have hid : A000521Mod32.qj * A000521Mod32.D = A000521Mod32.E4^3 := by
    rw [A000521Mod32.qj, mul_assoc, invOfUnit_mul _ _ (by simp [hD, hF0]), mul_one]
  have he := congrArg reduce25 hid
  rw [map_mul, hD, map_pow, map_pow] at he
  change reduce25 A000521Mod32.qj * f^24 = _ at he
  rw [map_mul, map_pow, map_pow]
  apply (hu.pow 24).mul_right_cancel
  change (reduce25 A000521Mod32.qj * H^6) * f^24 = f^6*f^24
  calc
    _ = H^6 * (reduce25 A000521Mod32.qj * f^24) := by ring
    _ = f^30 := by rw [he, ← h30]
    _ = _ := by ring

theorem aas_four_three :
    reduce25 (project34 A000521Mod32.qj) = reduce25 (10 * X^3 * F^48) :=
  aas_four_three_of_qj_eta aas_four_one_mul

#print axioms aas_four_one_mul
#print axioms aas_four_three
end A000521FiveDissection

end

section





/-!
# OEIS A000521: an exclusion using residues modulo 25

The coefficient congruence is assumed, not reproved here; it is Kolberg's
congruence reproduced and reproved by H.-F. Aas, equation (1.8):
https://www.mscand.dk/article/download/10717/8738/29666#page=1
-/

namespace OMA.A000521Mod25

def KolbergMod25 (c : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, n % 5 = 2 ∨ n % 5 = 3 →
    c n ≡ 10 * (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) [ZMOD 25]

private theorem int_prime_five : Prime (5 : ℤ) :=
  Int.prime_ofNat_iff.mpr (by decide)

theorem no_perfect_power_of_dvd_five_not_dvd_twentyfive (a : ℤ)
    (h5 : (5 : ℤ) ∣ a) (h25 : ¬ (25 : ℤ) ∣ a) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ a = y ^ m := by
  rintro ⟨y, m, hm, rfl⟩
  have hy : (5 : ℤ) ∣ y := int_prime_five.dvd_of_dvd_pow h5
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 + k := ⟨m - 2, by omega⟩
  apply h25
  rw [pow_add, mul_pow]
  exact ⟨z ^ 2 * (5 * z) ^ k, by ring⟩

theorem mod25_of_kolberg (c : ℕ → ℤ) (hk : KolbergMod25 c) (n : ℕ)
    (hn : n % 5 = 2 ∨ n % 5 = 3)
    (hs : ArithmeticFunction.sigma 1 n % 5 ≠ 0) :
    c n % 25 = 5 ∨ c n % 25 = 10 ∨ c n % 25 = 15 ∨ c n % 25 = 20 := by
  have hc := hk n hn
  change c n % 25 = (10 * (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ)) % 25 at hc
  have hn' : ¬ (5 : ℤ) ∣ (n : ℤ) := by
    exact_mod_cast (show ¬ 5 ∣ n by omega)
  have hs' : ¬ (5 : ℤ) ∣ (ArithmeticFunction.sigma 1 n : ℤ) := by
    exact_mod_cast (show ¬ 5 ∣ ArithmeticFunction.sigma 1 n by omega)
  set b : ℤ := 2 * (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) with hb
  have hb' : ¬ (5 : ℤ) ∣ b := by
    rw [hb]
    intro h
    rcases int_prime_five.dvd_mul.mp h with h | h
    · rcases int_prime_five.dvd_mul.mp h with h | h
      · norm_num at h
      · exact hn' h
    · exact hs' h
  have hre : 10 * (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) = 5 * b := by rw [hb]; ring
  rw [hre] at hc
  omega

theorem no_perfect_power_of_kolberg (c : ℕ → ℤ) (hk : KolbergMod25 c) (n : ℕ)
    (hn : n % 5 = 2 ∨ n % 5 = 3)
    (hs : ArithmeticFunction.sigma 1 n % 5 ≠ 0) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ c n = y ^ m := by
  have h := mod25_of_kolberg c hk n hn hs
  exact no_perfect_power_of_dvd_five_not_dvd_twentyfive _ (by omega) (by omega)

theorem no_perfect_power_prime_of_kolberg (c : ℕ → ℤ) (hk : KolbergMod25 c)
    (p : ℕ) (hp : p.Prime) (hr : p % 5 = 2 ∨ p % 5 = 3) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ c p = y ^ m := by
  apply no_perfect_power_of_kolberg c hk p hr
  have hsig : ArithmeticFunction.sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)
  rw [hsig]
  omega

private theorem sum_range_two_pow (a : ℕ) :
    (∑ i ∈ Finset.range a, (2 : ℕ) ^ i) + 1 = 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem two_pow_four_mul_add_mod5 (t r : ℕ) :
    2 ^ (4 * t + r) % 5 = 2 ^ r % 5 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 5).mp
  push_cast
  rw [pow_add, pow_mul]
  have h : (2 : ZMod 5) ^ 4 = 1 := by decide
  rw [h, one_pow, one_mul]

theorem no_perfect_power_two_pow_of_kolberg (c : ℕ → ℤ) (hk : KolbergMod25 c) (t : ℕ) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ c (2 ^ (4 * t + 1)) = y ^ m := by
  have h1 : 2 ^ (4 * t + 1) % 5 = 2 := two_pow_four_mul_add_mod5 t 1
  have h2 : 2 ^ (4 * t + 2) % 5 = 4 := two_pow_four_mul_add_mod5 t 2
  apply no_perfect_power_of_kolberg c hk _ (Or.inl h1)
  have hsum : ArithmeticFunction.sigma 1 (2 ^ (4 * t + 1)) + 1 = 2 ^ (4 * t + 2) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    exact sum_range_two_pow _
  omega

end OMA.A000521Mod25

#print axioms OMA.A000521Mod25.mod25_of_kolberg
#print axioms OMA.A000521Mod25.no_perfect_power_prime_of_kolberg
#print axioms OMA.A000521Mod25.no_perfect_power_two_pow_of_kolberg
end

section
open Finset
open scoped ArithmeticFunction.sigma
namespace AasConvolution

abbrev Quad := ℕ × ℕ × ℕ × ℕ
private def S (n : ℕ) : Finset Quad :=
  ((Icc 1 n) ×ˢ ((Icc 1 n) ×ˢ ((Icc 1 n) ×ˢ (Icc 1 n)))).filter
    (fun p => p.1*p.2.2.1 + p.2.1*p.2.2.2 = n)

private theorem memS {n a b x y : ℕ} :
    (a,b,x,y) ∈ S n ↔ 0<a ∧ 0<b ∧ 0<x ∧ 0<y ∧ a*x+b*y=n := by
  simp only [S, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨⟨hb,_⟩,⟨⟨hx,_⟩,⟨hy,_⟩⟩⟩⟩,he⟩
    exact ⟨ha,hb,hx,hy,he⟩
  · rintro ⟨ha,hb,hx,hy,he⟩
    have ax₁ := Nat.mul_le_mul_left a hx
    have ax₂ := Nat.mul_le_mul_right x ha
    have by₁ := Nat.mul_le_mul_left b hy
    have by₂ := Nat.mul_le_mul_right y hb
    simp only [Nat.mul_one, Nat.one_mul] at ax₁ ax₂ by₁ by₂
    exact ⟨⟨⟨ha,by omega⟩,⟨⟨hb,by omega⟩,⟨⟨hx,by omega⟩,⟨hy,by omega⟩⟩⟩⟩,he⟩

private def w (p : Quad) : ℤ := (p.1:ℤ)^2 + (p.2.1:ℤ)^2 - (p.1:ℤ)*p.2.1
private def u (p : Quad) : ℤ := (p.1:ℤ)*p.2.1
private def W (p : Quad) : ℤ := w p + 2*u p

private theorem weighted_reindex (n : ℕ) :
    (∑ p ∈ (S n).filter (fun p => p.1 ≠ p.2.1), w p) =
      ∑ p ∈ (S n).filter (fun p => p.2.2.1 ≠ p.2.2.2), W p := by
  classical
  let f : Quad → Quad := fun (a,b,x,y) =>
    if b<a then (a-b,b,x,y+x) else (a,b-a,x+y,y)
  let g : Quad → Quad := fun (a,b,x,y) =>
    if x<y then (a+b,b,x,y-x) else (a,a+b,x-y,y)
  refine sum_bij' (fun p _ => f p) (fun p _ => g p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ hp
    simp only [mem_filter,memS] at hp ⊢
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hab⟩ := hp
    by_cases h : b<a
    · have hbx : b*x ≤ a*x := Nat.mul_le_mul_right _ h.le
      simp [f,h,memS,show a-b>0 by omega,hb,hx,show y+x>0 by omega,
        Nat.sub_mul,Nat.mul_add]
      omega
    · have h' : a<b := by omega
      simp [f,h,memS,ha,show b-a>0 by omega,show x+y>0 by omega,hy,
        Nat.sub_mul,show a*y ≤ b*y by exact Nat.mul_le_mul_right _ h'.le,
        Nat.mul_add]
      omega
  · rintro ⟨a,b,x,y⟩ hp
    simp only [mem_filter,memS] at hp ⊢
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hxy⟩ := hp
    by_cases h : x<y
    · simp [g,h,memS,show a+b>0 by omega,hb,hx,show y-x>0 by omega,
        Nat.add_mul,Nat.mul_sub,show b*x ≤ b*y by exact Nat.mul_le_mul_left _ h.le]
      omega
    · have h' : y<x := by omega
      have hay : a*y ≤ a*x := Nat.mul_le_mul_left _ h'.le
      simp [g,h,memS,ha,show a+b>0 by omega,show x-y>0 by omega,hy,
        Nat.add_mul,Nat.mul_sub]
      omega
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hab⟩ := mem_filter.mp hp |>.imp memS.mp id
    by_cases h : b<a
    · simp [f,g,h,show x<y+x by omega,show a-b+b=a by omega]
    · simp [f,g,h,show ¬ x+y<y by omega,show a+(b-a)=b by omega]
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hxy⟩ := mem_filter.mp hp |>.imp memS.mp id
    by_cases h : x<y
    · simp [f,g,h,show b<a+b by omega,show y-x+x=y by omega]
    · simp [f,g,h,show ¬ a+b<a by omega,show x-y+y=x by omega]
  · rintro ⟨a,b,x,y⟩ hp
    have hab := (mem_filter.mp hp).2
    change a ≠ b at hab
    by_cases h : b<a
    · simp [f,w,u,W,h,Nat.cast_sub h.le]
      ring
    · simp [f,w,u,W,h,Nat.cast_sub (show a≤b by omega)]
      ring

private theorem weighted_diagonals (n : ℕ) :
    2*(∑ p ∈ S n, u p) =
      (∑ p ∈ (S n).filter (fun p => p.2.2.1 = p.2.2.2), W p) -
      (∑ p ∈ (S n).filter (fun p => p.1 = p.2.1), w p) := by
  classical
  have ha := sum_filter_add_sum_filter_not (s := S n) (p := fun p : Quad => p.1 = p.2.1) w
  have hx := sum_filter_add_sum_filter_not (s := S n)
    (p := fun p : Quad => p.2.2.1 = p.2.2.2) W
  have h := weighted_reindex n
  unfold W at hx h ⊢
  simp only [sum_add_distrib, ← mul_sum] at hx h ⊢
  linear_combination ha - hx - h

private def J (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  n.divisors.sigma (fun d => Ioo 0 (n/d))

private theorem diagY (n : ℕ) (hn : 0<n) :
    (∑ p ∈ (S n).filter (fun p => p.2.2.1=p.2.2.2), W p) =
      ∑ d ∈ n.divisors, ∑ i ∈ Ioo 0 (n/d), W (i,n/d-i,d,d) := by
  classical
  rw [sum_sigma' n.divisors (fun d => Ioo 0 (n/d))
    (fun d i => W (i,n/d-i,d,d))]
  refine sum_bij' (fun p _ => ⟨p.2.2.1,p.1⟩)
    (fun p _ => (p.2,n/p.1-p.2,p.1,p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hxy⟩ := (mem_filter.mp hp).imp memS.mp id
    change x=y at hxy
    subst y
    have hh : (a+b)*x=n := by simpa [Nat.add_mul] using he
    have hd : n/x=a+b := Nat.div_eq_of_eq_mul_left hx hh.symm
    have hlt : a < n/x := by rw [hd]; omega
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a+b,by rw [Nat.mul_comm]; exact hh.symm⟩,hn.ne'⟩,
      mem_Ioo.mpr ⟨ha,hlt⟩⟩
  · rintro ⟨d,i⟩ hp
    simp only [mem_sigma,mem_Ioo] at hp
    change (d ∈ n.divisors) ∧ (0 < i) ∧ (i < n / d) at hp
    obtain ⟨hd,hi,hie⟩ := hp
    have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    change (i,n/d-i,d,d) ∈ (S n).filter (fun p => p.2.2.1=p.2.2.2)
    simp only [mem_filter,memS]
    refine ⟨⟨hi,by omega,Nat.pos_of_mem_divisors hd,Nat.pos_of_mem_divisors hd,?_⟩,by trivial⟩
    rw [← Nat.add_mul, show i+(n/d-i)=n/d by omega, he]
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hxy⟩ := (mem_filter.mp hp).imp memS.mp id
    change x=y at hxy
    subst y
    have hh : (a+b)*x=n := by simpa [Nat.add_mul] using he
    have hd : n/x=a+b := Nat.div_eq_of_eq_mul_left hx hh.symm
    simp [hd]
  · intros; rfl
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hxy⟩ := (mem_filter.mp hp).imp memS.mp id
    change x=y at hxy
    subst y
    have hh : (a+b)*x=n := by simpa [Nat.add_mul] using he
    have hd : n/x=a+b := Nat.div_eq_of_eq_mul_left hx hh.symm
    simp [hd]

private theorem diagA (n : ℕ) (hn : 0<n) :
    (∑ p ∈ (S n).filter (fun p => p.1=p.2.1), w p) =
      ∑ d ∈ n.divisors, ∑ i ∈ Ioo 0 (n/d), w (d,d,i,n/d-i) := by
  classical
  rw [sum_sigma' n.divisors (fun d => Ioo 0 (n/d))
    (fun d i => w (d,d,i,n/d-i))]
  refine sum_bij' (fun p _ => ⟨p.1,p.2.2.1⟩)
    (fun p _ => (p.1,p.1,p.2,n/p.1-p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hab⟩ := (mem_filter.mp hp).imp memS.mp id
    change a=b at hab
    subst b
    have hh : a*(x+y)=n := by simpa [Nat.mul_add] using he
    have hd : n/a=x+y := Nat.div_eq_of_eq_mul_right ha hh.symm
    have hlt : x < n/a := by rw [hd]; omega
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x+y,hh.symm⟩,hn.ne'⟩,
      mem_Ioo.mpr ⟨hx,hlt⟩⟩
  · rintro ⟨d,i⟩ hp
    have hp' := (mem_sigma.mp hp).imp id mem_Ioo.mp
    change (d ∈ n.divisors) ∧ (0 < i) ∧ (i < n / d) at hp'
    obtain ⟨hd,hi,hie⟩ := hp'
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    change (d,d,i,n/d-i) ∈ (S n).filter (fun p => p.1=p.2.1)
    simp only [mem_filter,memS]
    refine ⟨⟨Nat.pos_of_mem_divisors hd,Nat.pos_of_mem_divisors hd,hi,by omega,?_⟩,by trivial⟩
    rw [← Nat.mul_add, show i+(n/d-i)=n/d by omega, he]
  · rintro ⟨a,b,x,y⟩ hp
    obtain ⟨⟨ha,hb,hx,hy,he⟩,hab⟩ := (mem_filter.mp hp).imp memS.mp id
    change a=b at hab
    subst b
    have hh : a*(x+y)=n := by simpa [Nat.mul_add] using he
    have hd : n/a=x+y := Nat.div_eq_of_eq_mul_right ha hh.symm
    simp [hd]
  · intros; rfl
  · rintro ⟨a,b,x,y⟩ hp
    have hab := (mem_filter.mp hp).2
    change a=b at hab
    simp [w,hab]

private def K (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Ioo 0 n).sigma fun k => k.divisors ×ˢ (n-k).divisors

private theorem asConvolution (n : ℕ) :
    (∑ p ∈ S n, u p) =
      ∑ k ∈ Ioo 0 n, (σ 1 k : ℤ)*(σ 1 (n-k) : ℤ) := by
  classical
  have re : (∑ p ∈ S n, u p) =
      ∑ p ∈ K n, (p.2.1:ℤ)*p.2.2 := by
    refine sum_bij' (fun p _ => ⟨p.1*p.2.2.1,p.1,p.2.1⟩)
      (fun p _ => (p.2.1,p.2.2,p.1/p.2.1,(n-p.1)/p.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b,x,y⟩ hp
      obtain ⟨ha,hb,hx,hy,he⟩ := memS.mp hp
      have hax := Nat.mul_pos ha hx
      have hby := Nat.mul_pos hb hy
      have hs : n-a*x=b*y := by omega
      simp only [K,mem_sigma,mem_Ioo,mem_product,Nat.mem_divisors]
      exact ⟨⟨hax,by omega⟩,⟨dvd_mul_right a x,hax.ne'⟩,
        ⟨⟨y,hs⟩,by omega⟩⟩
    · rintro ⟨k,a,b⟩ hp
      simp only [K,mem_sigma,mem_Ioo,mem_product] at hp
      obtain ⟨⟨hk,hkn⟩,ha,hb⟩ := hp
      have ea := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      have eb := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
      exact memS.mpr ⟨Nat.pos_of_mem_divisors ha,Nat.pos_of_mem_divisors hb,
        by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at ea; omega,
        by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at eb; omega,
        by rw [ea,eb]; omega⟩
    · rintro ⟨a,b,x,y⟩ hp
      obtain ⟨ha,hb,hx,hy,he⟩ := memS.mp hp
      have hs : n-a*x=b*y := by omega
      simp [hs, Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel_left _ hb]
    · rintro ⟨k,a,b⟩ hp
      simp only [K,mem_sigma,mem_Ioo,mem_product] at hp
      simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2.1)]
    · intros
      rfl
  rw [re,K,sum_sigma]
  apply sum_congr rfl
  intro k _
  simp only [ArithmeticFunction.sigma_apply,pow_one,Nat.cast_sum,Finset.sum_product]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]

private theorem moments (e : ℕ) (he : 0<e) :
    (2*(∑ i ∈ Ioo 0 e, (i:ℤ)) = (e:ℤ)*(e-1)) ∧
    (6*(∑ i ∈ Ioo 0 e, (i:ℤ)^2) = (e:ℤ)*(e-1)*(2*(e:ℤ)-1)) ∧
    ((↑((Ioo 0 e).card) : ℤ) = (e:ℤ)-1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hz : e=0
    · subst e
      have hz : Ioo (0:ℕ) 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := mem_Ioo.mp hi
        omega
      simp [hz]
    · have hp : 0<e := by omega
      obtain ⟨h1,h2,h3⟩ := ih hp
      have hs : Ioo 0 (e+1) = insert e (Ioo 0 e) := by
        ext i
        simp only [mem_Ioo,mem_insert]
        omega
      have hm : e ∉ Ioo 0 e := by simp
      simp only [hs,sum_insert hm,card_insert_of_notMem hm,
        Nat.cast_add,Nat.cast_one]
      constructor
      · linear_combination h1
      constructor
      · linear_combination h2
      · linear_combination h3

private theorem diagPoly (d e : ℕ) (he : 0<e) :
    6*(∑ i ∈ Ioo 0 e, (W (i,e-i,d,d) - w (d,d,i,e-i))) =
      5*(e:ℤ)^3-6*(e:ℤ)^2+e-6*((e:ℤ)-1)*(d:ℤ)^2 := by
  have hw : (∑ i ∈ Ioo 0 e, (W (i,e-i,d,d) - w (d,d,i,e-i))) =
      ∑ i ∈ Ioo 0 e, ((e:ℤ)^2-(d:ℤ)^2 - (e:ℤ)*i + (i:ℤ)^2) := by
    apply sum_congr rfl
    intro i hi
    have hle := (mem_Ioo.mp hi).2.le
    simp only [W,w,u,Nat.cast_sub hle]
    ring
  obtain ⟨h1,h2,h3⟩ := moments e he
  rw [hw]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,h3]
  linear_combination (-3*(e:ℤ))*h1+h2

theorem sigma_one_convolution_exact (n : ℕ) (hn : 0<n) :
    12*(∑ k ∈ Ioo 0 n, (σ 1 k : ℤ)*(σ 1 (n-k) : ℤ)) =
      5*(σ 3 n : ℤ)+(1-6*(n:ℤ))*(σ 1 n : ℤ) := by
  have h := weighted_diagonals n
  rw [asConvolution,diagY n hn,diagA n hn,← sum_sub_distrib] at h
  simp_rw [← sum_sub_distrib] at h
  have hd : 6*(∑ d ∈ n.divisors, ∑ i ∈ Ioo 0 (n/d),
      (W (i,n/d-i,d,d)-w (d,d,i,n/d-i))) =
      ∑ d ∈ n.divisors,
        (5*((n/d:ℕ):ℤ)^3-6*((n/d:ℕ):ℤ)^2+((n/d:ℕ):ℤ)-
         6*(((n/d:ℕ):ℤ)-1)*(d:ℤ)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    apply diagPoly
    have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at he
    omega
  have hTerm :
      (∑ d ∈ n.divisors,
        (5*((n/d:ℕ):ℤ)^3-6*((n/d:ℕ):ℤ)^2+((n/d:ℕ):ℤ)-
         6*(((n/d:ℕ):ℤ)-1)*(d:ℤ)^2)) =
      ∑ d ∈ n.divisors,
        (5*((n/d:ℕ):ℤ)^3-6*((n/d:ℕ):ℤ)^2+((n/d:ℕ):ℤ)-
         6*(n:ℤ)*d+6*(d:ℤ)^2) := by
    apply sum_congr rfl
    intro d hd
    have hh : ((n/d:ℕ):ℤ)*(d:ℤ)=n := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    linear_combination (-6*(d:ℤ))*hh
  rw [hTerm] at hd

  have aux1 := Nat.sum_div_divisors n (fun d => (d:ℤ))
  have aux2 := Nat.sum_div_divisors n (fun d => (d:ℤ)^2)
  have aux3 := Nat.sum_div_divisors n (fun d => (d:ℤ)^3)
  conv at hd =>
    rhs
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,aux1,aux2,aux3]
  conv =>
    rhs
    simp only [ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow,pow_one]
  linear_combination 6*h+hd

theorem sigma_one_convolution_mod5 (n : ℕ) (hn : 0<n) :
    (∑ k ∈ Ioo 0 n, (σ 1 k : ZMod 5)*(σ 1 (n-k) : ZMod 5)) =
      2*((n:ZMod 5)-1)*(σ 1 n : ZMod 5) := by
  have h := congrArg (Int.castRingHom (ZMod 5)) (sigma_one_convolution_exact n hn)
  simp only [map_add,map_sub,map_mul,map_sum,map_ofNat,map_one,map_natCast] at h
  have h12 : (12 : ZMod 5) = 2 := by decide
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h6 : (6 : ZMod 5) = 1 := by decide
  rw [h12,h5,h6,zero_mul,zero_add,one_mul] at h
  calc
    _ = 3*(2*(∑ k ∈ Ioo 0 n, (σ 1 k : ZMod 5)*(σ 1 (n-k) : ZMod 5))) := by
      rw [← mul_assoc, show (3 : ZMod 5)*2=1 by decide,one_mul]
    _ = 3*((1-(n:ZMod 5))*(σ 1 n : ZMod 5)) := by rw [h]
    _ = (-3 : ZMod 5)*((n:ZMod 5)-1)*(σ 1 n : ZMod 5) := by ring
    _ = _ := by rw [show (-3 : ZMod 5) = 2 by decide]
#print axioms sigma_one_convolution_mod5

end AasConvolution

end

section
open PowerSeries
namespace AasFive
abbrev R5 := PowerSeries (ZMod 5)
noncomputable def theta (A : R5) : R5 := X * derivative (ZMod 5) A

private theorem theta_mul (A B : R5) : theta (A*B) = theta A * B + A * theta B := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

theorem delta_second {P Δ : R5}
    (hP : P^2 = 1 + 2*Δ)
    (hD : 2*theta P = P^2 - 1) :
    theta P = Δ ∧ theta (theta Δ) = Δ + 3*Δ^2 := by
  have hc : (3 : R5) * 2 = 1 := by
    rw [← map_ofNat (C (R := ZMod 5)) 3, ← map_ofNat (C (R := ZMod 5)) 2, ← map_mul,
      show (3 : ZMod 5) * 2 = 1 by decide, map_one]
  have cancel (A B : R5) (h : 2*A=2*B) : A=B := by
    calc
      A = 3*(2*A) := by rw [← mul_assoc, hc, one_mul]
      _ = 3*(2*B) := by rw [h]
      _ = B := by rw [← mul_assoc, hc, one_mul]
  have h1 : theta P = Δ := by
    apply cancel
    rw [hD, hP]
    ring
  have h2 : theta Δ = P*Δ := by
    have hh := congrArg theta hP
    change theta (P^2) = theta (1 + 2*Δ) at hh
    have ht (A : R5) : theta (1+2*A) = 2*theta A := by
      have ht' : 1+2*A = 1+(A+A) := by ring
      rw [ht']
      simp [theta, mul_add, two_mul]
    rw [ht, pow_two, theta_mul, h1] at hh
    apply cancel
    linear_combination -hh
  refine ⟨h1, ?_⟩
  rw [h2, theta_mul, h1, h2, ← mul_assoc P P Δ, ← pow_two P, hP]
  ring

theorem coeff_theta (A : R5) (n : ℕ) :
    coeff n (theta A) = coeff n A * (n : ZMod 5) := by
  cases n with
  | zero =>
    simp [theta, coeff_zero_eq_constantCoeff]
  | succ n =>
    unfold theta
    rw [← pow_one (X : R5), coeff_X_pow_mul, coeff_derivative]
    simp only [Nat.cast_add, Nat.cast_one]

theorem coeff_delta_sq {P Δ : R5} (hP : P^2 = 1+2*Δ)
    (hD : 2*theta P = P^2 - 1) (n : ℕ) :
    coeff n (Δ^2) = 2*((n : ZMod 5)^2-1)*(coeff n P*(n : ZMod 5)) := by
  obtain ⟨h1,h2⟩ := delta_second hP hD
  have hc := congrArg (coeff n) h2
  have hf := congrArg (coeff n) h1
  have h3 : (3 : R5) = C (3 : ZMod 5) := (map_ofNat _ _).symm
  rw [h3] at hc
  simp only [map_add, coeff_C_mul, coeff_theta] at hc
  rw [coeff_theta] at hf
  calc
    coeff n (Δ^2) = 2*(3*coeff n (Δ^2)) := by
      rw [← mul_assoc, show (2 : ZMod 5)*3=1 by decide, one_mul]
    _ = _ := by rw [hf]; linear_combination -2 * hc

#print axioms coeff_delta_sq
end AasFive

namespace AasFive
open PowerSeries Finset
open scoped ArithmeticFunction.sigma

noncomputable def P : R5 := PowerSeries.mk fun n =>
  if n = 0 then 1 else (σ 1 n : ZMod 5)

theorem ramanujan_mod5 : 2 * theta P = P^2 - 1 := by
  ext n
  cases n with
  | zero =>
    simp [theta, P, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [show (2 : R5) = C (2 : ZMod 5) by exact (map_ofNat _ _).symm,
      coeff_C_mul, coeff_theta, map_sub, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hset : Finset.Ioo 0 (k+1) = (Finset.range k).image Nat.succ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hi
        exact ⟨i-1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    have hc := AasConvolution.sigma_one_convolution_mod5 (n := k+1) (by omega)
    rw [hset, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at hc
    have hs : (∑ i ∈ Finset.range k, coeff (i+1) P * coeff (k+1-(i+1)) P) =
        ∑ i ∈ Finset.range k, (σ 1 (i+1) : ZMod 5) * (σ 1 (k+1-(i+1)) : ZMod 5) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [P, show k-i ≠ 0 by omega]
    rw [hs, hc]
    simp [P]
    ring

noncomputable def reduce5 := PowerSeries.map (Int.castRingHom (ZMod 5))

theorem reduce5_eisenstein_four :
    reduce5 (PowerSeries.mk (fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ))) = 1 := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [reduce5]
  · simp [reduce5, hn, show (240 : ZMod 5) = 0 by decide]

theorem reduce5_eisenstein_six :
    reduce5 (PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (σ 5 n : ℤ))) = P := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [reduce5, P]
  · have hσ : (σ 5 n : ZMod 5) = (σ 1 n : ZMod 5) := by
      simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, pow_one]
      apply Finset.sum_congr rfl
      intro i _
      exact @ZMod.pow_card 5 ⟨by decide⟩ (i : ZMod 5)
    simp only [reduce5, coeff_map, Int.coe_castRingHom, P, coeff_mk, if_neg hn,
      Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat, hσ]
    rw [show (-504 : ZMod 5) = 1 by decide, one_mul]

theorem p_sq_of_discriminant {Δ : PowerSeries ℤ}
    (h : PowerSeries.mk (fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ)) ^ 3 -
         PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (σ 5 n : ℤ)) ^ 2 = 1728 * Δ) :
    P^2 = 1 + 2 * reduce5 Δ := by
  have hh := congrArg (fun S => reduce5 S) h
  simp only [map_sub, map_pow, map_mul, map_ofNat, reduce5_eisenstein_four,
    reduce5_eisenstein_six, one_pow] at hh
  have hc : (1728 : R5) + 2 = 0 := by
    rw [← map_ofNat (C (R := ZMod 5)) 1728, ← map_ofNat (C (R := ZMod 5)) 2,
      ← map_add, show (1728 : ZMod 5) + 2 = 0 by decide, map_zero]
  linear_combination -hh - hc * reduce5 Δ

theorem coeff_delta_sq_residue {Δ : PowerSeries ℤ} (hP : P^2 = 1 + 2 * reduce5 Δ)
    (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3) :
    ((coeff (R := ℤ) n (Δ^2) : ℤ) : ZMod 5) = (n : ZMod 5) * (σ 1 n : ZMod 5) := by
  have H := coeff_delta_sq hP ramanujan_mod5 n
  change coeff n ((PowerSeries.map (Int.castRingHom (ZMod 5)) Δ)^2) = _ at H
  have hmap := (PowerSeries.map (Int.castRingHom (ZMod 5))).map_pow Δ 2
  rw [← hmap, coeff_map, Int.coe_castRingHom] at H
  have h0 : n ≠ 0 := by omega
  have h4 : (n : ZMod 5)^2 = 4 := by
    rcases hn with h | h
    · have h' : (n : ZMod 5) = 2 := (ZMod.natCast_eq_natCast_iff' n 2 5).mpr h
      rw [h']; decide
    · have h' : (n : ZMod 5) = 3 := (ZMod.natCast_eq_natCast_iff' n 3 5).mpr h
      rw [h']; decide
  simpa [P, h0, h4, show (2 : ZMod 5) * (4-1) = 1 by decide, mul_comm] using H

theorem modEq_ten_mul_of_cast {a b : ℤ} (h : (a : ZMod 5) = (b : ZMod 5)) :
    10*a ≡ 10*b [ZMOD 25] := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 5).mp h
  apply Int.modEq_iff_dvd.mpr
  use 2*k
  linear_combination 10 * hk

theorem kolberg_of_project34 {Q Δ : PowerSeries ℤ}
    (hproj : reduce25 (project34 Q) = reduce25 (10 * X * Δ^2))
    (hP : P^2 = 1 + 2 * reduce5 Δ) :
    OMA.A000521Mod25.KolbergMod25 (fun n => coeff (n + 1) Q) := by
  intro n hn
  have hn' : (n + 1) % 5 = 3 ∨ (n + 1) % 5 = 4 := by omega
  have hc := congrArg (coeff (n+1)) hproj
  have hs : coeff (n+1) (X * Δ^2) = coeff n (Δ^2) := by
    simpa only [pow_one] using (coeff_X_pow_mul (Δ^2) 1 n)
  have hc' : coeff (n+1) (10 * X * Δ^2) = 10 * coeff n (Δ^2) := by
    rw [mul_assoc, ← map_ofNat (C (R := ℤ)) 10, coeff_C_mul, hs]
  simp only [reduce25, coeff_map, Int.coe_castRingHom, project34, coeff_mk, if_pos hn', hc'] at hc
  have hr := coeff_delta_sq_residue hP n hn
  have hl := modEq_ten_mul_of_cast (a := coeff n (Δ^2))
    (b := (n : ℤ) * (σ 1 n : ℤ)) (by simpa only [Int.cast_mul, Int.cast_natCast] using hr)
  exact ((ZMod.intCast_eq_intCast_iff _ _ 25).mp hc).trans (by simpa [mul_assoc] using hl)
end AasFive

namespace OMA.A000521Mod25
open PowerSeries AasFive
local notation "a521" => OMA.S_oeis_a000521.a

theorem kolbergMod25_a000521 : KolbergMod25 a521 := by
  let Δ : PowerSeries ℤ := X * OMA.S_oeis_a000521.D
  have hp : AasFive.P^2 = 1 + 2 * reduce5 Δ :=
    p_sq_of_discriminant OMA.S_oeis_a000521.E4_cube_sub_E6Z_sq
  have hD : OMA.S_oeis_a000521.D = (pentagonalSeries ℤ)^24 :=
    A000521TriangularConclude.denom_eq_pentagonalSeries_pow_mod25_bridge
  have h : X^3 * (pentagonalSeries ℤ)^48 = X * Δ^2 := by
    dsimp only [Δ]
    rw [hD]
    ring
  apply kolberg_of_project34 (Q := OMA.S_oeis_a000521.qj) (Δ := Δ) _ hp
  have ha := A000521FiveDissection.aas_four_three
  change reduce25 (project34 OMA.S_oeis_a000521.qj) =
    reduce25 (10 * X^3 * (pentagonalSeries ℤ)^48) at ha
  simpa only [mul_assoc, h] using ha

theorem no_perfect_power_prime_a000521 (p : ℕ) (hp : p.Prime)
    (hr : p % 5 = 2 ∨ p % 5 = 3) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ a521 p = y^m :=
  no_perfect_power_prime_of_kolberg a521 kolbergMod25_a000521 p hp hr

theorem no_perfect_power_two_pow_a000521 (t : ℕ) :
    ¬ ∃ (y : ℤ) (m : ℕ), 2 ≤ m ∧ a521 (2^(4*t+1)) = y^m :=
  no_perfect_power_two_pow_of_kolberg a521 kolbergMod25_a000521 t

#print axioms kolbergMod25_a000521
#print axioms no_perfect_power_prime_a000521
#print axioms no_perfect_power_two_pow_a000521
end OMA.A000521Mod25

end
