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

private theorem D_const : PowerSeries.constantCoeff D = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [D]

private theorem qj_mul_D : qj * D = E4^3 := by
  rw [qj, mul_assoc, PowerSeries.invOfUnit_mul _ _ (by simpa using D_const), mul_one]

theorem qan_taylor_coeff (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n qan 0 = ((PowerSeries.coeff (R:=ℤ) n qj : ℤ) : ℂ) := by
  let M := PowerSeries.map (Int.castRingHom ℂ)
  have he : AnalyticAt ℂ Ean 0 := Ean_diff.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have hd : AnalyticAt ℂ Dan 0 := Dan_diff.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have hj : AnalyticAt ℂ qan 0 := qan_diff.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have Heq : (qan * Dan) =ᶠ[𝓝 0] (Ean * Ean * Ean) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with q hq
    have hc : Dan q ≠ 0 := Dan_nonzero q (by simpa only [Metric.mem_ball, dist_zero_right] using hq)
    change Ean q ^ 3 / Dan q * Dan q = Ean q * Ean q * Ean q
    rw [div_mul_cancel₀ _ hc]
    ring
  have H := taylorPS_congr Heq
  rw [taylorPS_mul hj hd, taylorPS_mul (he.mul he) he, taylorPS_mul he he,
    Ean_taylor, Dan_taylor] at H
  have hm : M qj * M D = (M E4)^3 := by rw [← map_mul, qj_mul_D, map_pow]
  have hD : M D * M (PowerSeries.invOfUnit D 1) = 1 := by
    rw [mul_comm, ← map_mul, PowerSeries.invOfUnit_mul _ _ (by simpa using D_const), map_one]
  have hk : taylorPS qan * M D = M qj * M D := H.trans (by rw [hm]; ring)
  have h := congrArg (· * M (PowerSeries.invOfUnit D 1)) hk
  simp only [mul_assoc, hD, mul_one] at h
  have hn := congrArg (PowerSeries.coeff n) h
  simpa only [M, taylorPS, PowerSeries.coeff_mk, PowerSeries.coeff_map, Int.coe_castRingHom] using hn

theorem qan_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff (R:=ℤ) n qj : ℤ) : ℂ)*q^n) (qan q) := by
  have h := Complex.hasSum_taylorSeries_on_ball qan_diff
    (show q ∈ Metric.ball (0:ℂ) 1 by simpa only [Metric.mem_ball, dist_zero_right] using hq)
  have hh (n : ℕ) : (n.factorial:ℂ)⁻¹ • (q-0)^n • iteratedDeriv n qan 0 =
      ((PowerSeries.coeff (R:=ℤ) n qj : ℤ) : ℂ)*q^n := by
    rw [← qan_taylor_coeff n]
    simp only [sub_zero, smul_eq_mul]
    ring
  simpa only [hh] using h

#print axioms qan_taylor_coeff
#print axioms qan_hasSum
end OMA.S_oeis_a000521

open scoped Interval Real
namespace OMA.S_oeis_a000521

theorem a_circleIntegral (n : ℕ) {R : ℝ} (hR : 0 < R) (h1 : R < 1) :
    (∮ z in C(0, R), (1 / z^(n+2)) * qan z) =
      (2 * (Real.pi : ℂ) * Complex.I) * (a n : ℂ) := by
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR (n+1)
    (qan_diff.mono (Metric.closedBall_subset_ball h1))
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I / ((n+1).factorial : ℂ)) *
        iteratedDeriv (n+1) qan 0 := by
      simpa only [sub_zero, smul_eq_mul] using hc
    _ = _ := by
      rw [div_eq_mul_inv, mul_assoc, qan_taylor_coeff, a]

#print axioms a_circleIntegral
end OMA.S_oeis_a000521

open ModularForm EisensteinSeries UpperHalfPlane
namespace OMA.S_oeis_a000521

theorem qan_eq_q_mul_j (τ : ℍ) :
    qan (Function.Periodic.qParam 1 τ) =
      Function.Periodic.qParam 1 τ * ((E₄ τ)^3 / ModularForm.discriminant τ) := by
  have hq : ‖Function.Periodic.qParam 1 (τ:ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one τ.2
  have hq0 := Function.Periodic.qParam_ne_zero (h:=1) (τ:ℂ)
  have hd := Dan_nonzero _ hq
  rw [qan, Ean, SlashInvariantFormClass.eq_cuspFunction E₄ τ
    one_mem_strictPeriods_SL one_ne_zero, ModularForm.discriminant_eq_q_prod]
  change (E₄ τ)^3 / Dan (Function.Periodic.qParam 1 τ) =
    Function.Periodic.qParam 1 τ * ((E₄ τ)^3 / (Function.Periodic.qParam 1 τ * Dan (Function.Periodic.qParam 1 τ)))
  field_simp

#print axioms qan_eq_q_mul_j
end OMA.S_oeis_a000521

open scoped Interval Real
open EisensteinSeries
namespace OMA.S_oeis_a000521

private def horTau (y : ℝ) (hy : 0 < y) (x : ℝ) : UpperHalfPlane :=
  ⟨(x:ℂ)+(y:ℂ)*Complex.I, by simpa using hy⟩

private theorem hor_circleMap (y x : ℝ) :
    circleMap 0 (Real.exp (-2*Real.pi*y)) ((2*Real.pi)*x) =
      Function.Periodic.qParam 1 ((x:ℂ)+(y:ℂ)*Complex.I) := by
  simp only [circleMap, Complex.ofReal_exp, ← Complex.exp_add, zero_add,
    Function.Periodic.qParam, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  linear_combination -(2*(Real.pi:ℂ)*(y:ℂ))*Complex.I_sq

theorem a_horizontalIntegral (n : ℕ) (y : ℝ) (hy : 0 < y) :
    (a n : ℂ) =
      ∫ x in (0:ℝ)..1,
        ((E₄ (horTau y hy x))^3 / ModularForm.discriminant (horTau y hy x)) *
          Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I) * (n:ℂ) *
            ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  let R := Real.exp (-2*Real.pi*y)
  have hR : 0 < R := Real.exp_pos _
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hy])
  let g (x : ℝ) : ℂ :=
    ((E₄ (horTau y hy x))^3 / ModularForm.discriminant (horTau y hy x)) *
      Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I) * (n:ℂ) * ((x:ℂ)+(y:ℂ)*Complex.I))
  let F (θ : ℝ) : ℂ :=
    deriv (circleMap 0 R) θ • ((1 / (circleMap 0 R θ)^(n+2)) * qan (circleMap 0 R θ))
  have hs : (∫ θ in (0:ℝ)..2*Real.pi, F θ) =
    (2*Real.pi) • (∫ x in (0:ℝ)..1, F ((2*Real.pi)*x)) := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) F (2*Real.pi)).symm
  have he (x : ℝ) : F ((2*Real.pi)*x) = Complex.I * g x := by
    let τ := horTau y hy x
    let q := Function.Periodic.qParam 1 (τ:ℂ)
    let w : ℂ := 2*(Real.pi:ℂ)*Complex.I*(τ:ℂ)
    have hq : q ≠ 0 := Function.Periodic.qParam_ne_zero _
    have hqexp : q = Complex.exp w := by
      simp only [q, w, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    have hex : Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I) * (n:ℂ) *
          ((x:ℂ)+(y:ℂ)*Complex.I)) = (q^n)⁻¹ := by
      rw [hqexp, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      change -(2 * (Real.pi:ℂ) * Complex.I) * (n:ℂ) * (τ:ℂ) = -((n:ℂ)*w)
      dsimp [w]
      ring
    dsimp only [F, g]
    rw [deriv_circleMap, hor_circleMap y x]
    change (q*Complex.I) • ((1/q^(n+2))*qan q) = _
    rw [qan_eq_q_mul_j τ, hex, smul_eq_mul, pow_add]
    field_simp
    ring
  have hint := a_circleIntegral n hR hR1
  change (∫ θ in (0:ℝ)..2*Real.pi, F θ) = _ at hint
  rw [hs] at hint
  simp_rw [he] at hint
  rw [intervalIntegral.integral_const_mul, Complex.real_smul, ← mul_assoc] at hint
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hint
  exact (mul_left_cancel₀ (by exact Complex.two_pi_I_ne_zero) hint).symm

#print axioms a_horizontalIntegral
end OMA.S_oeis_a000521


open scoped Real Topology
open UpperHalfPlane
namespace OMA.S_oeis_a000521

noncomputable def jReg (τ : UpperHalfPlane) : ℂ :=
  jUpper τ - (Function.Periodic.qParam 1 (τ:ℂ))⁻¹

private theorem qj_coeff_zero : PowerSeries.coeff (R:=ℤ) 0 qj = 1 := by
  have hh := congrArg (PowerSeries.constantCoeff (R:=ℤ)) qj_mul_D
  have he : PowerSeries.constantCoeff E4 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [E4]
  simp only [map_mul, map_pow, D_const, he, mul_one, one_pow] at hh
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem qan_zero : qan 0 = 1 := by
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
    qj_coeff_zero, Int.cast_one] using qan_taylor_coeff 0

theorem jReg_hasSum (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ => (a n:ℂ)*(Function.Periodic.qParam 1 (τ:ℂ))^n) (jReg τ) := by
  let q := Function.Periodic.qParam 1 (τ:ℂ)
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one zero_lt_one τ.2
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hs := (hasSum_nat_add_iff' 1).2 (qan_hasSum q hq)
  have h := hs.mul_right q⁻¹
  have hr : (qan q - 1) * q⁻¹ = jReg τ := by
    change (qan q - 1)*q⁻¹ = jUpper τ - q⁻¹
    rw [qan_eq_q_mul_j τ]
    change (q*jUpper τ-1)*q⁻¹ = jUpper τ-q⁻¹
    field_simp
  have hterm (n : ℕ) : ((PowerSeries.coeff (R:=ℤ) (n+1) qj : ℤ):ℂ)*q^(n+1)*q⁻¹ =
      (a n:ℂ)*q^n := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq0, mul_one, a]
  simpa only [Finset.sum_range_one, qj_coeff_zero, Int.cast_one, pow_zero, mul_one, hr, hterm] using h

theorem jUpper_pole_split (τ : UpperHalfPlane) :
    jUpper τ = Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(τ:ℂ))) + jReg τ := by
  have hex : Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(τ:ℂ))) =
      (Function.Periodic.qParam 1 (τ:ℂ))⁻¹ := by
    simp [Function.Periodic.qParam, Complex.exp_neg]
  rw [hex, jReg]
  ring

private theorem jReg_eq_dslope (τ : UpperHalfPlane) :
    jReg τ = dslope qan 0 (Function.Periodic.qParam 1 (τ:ℂ)) := by
  let q := Function.Periodic.qParam 1 (τ:ℂ)
  have hq : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [dslope_of_ne _ hq, slope_def_field, sub_zero, qan_zero, qan_eq_q_mul_j τ]
  change jUpper τ - q⁻¹ = (q*jUpper τ-1)/q
  field_simp

theorem jReg_uniform_bound : ∃ M : ℝ, ∀ τ : UpperHalfPlane,
    (1/2:ℝ) ≤ τ.im → ‖jReg τ‖ ≤ M := by
  let r := Real.exp (-Real.pi)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hdiff : DifferentiableAt ℂ qan 0 :=
    (qan_diff.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)).differentiableAt
  have hcc : ContinuousOn (dslope qan 0) (Metric.closedBall (0:ℂ) r) :=
    (continuousOn_dslope (Metric.closedBall_mem_nhds _ hr)).2
      ⟨(qan_diff.mono (Metric.closedBall_subset_ball hr1)).continuousOn, hdiff⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hcc
  refine ⟨M, fun τ hτ => ?_⟩
  rw [jReg_eq_dslope]
  apply hM
  rw [Metric.mem_closedBall, dist_zero_right, Function.Periodic.norm_qParam]
  apply Real.exp_le_exp.mpr
  dsimp [r]
  rw [div_one]
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hτ)]

#print axioms jReg_hasSum
#print axioms jUpper_pole_split
#print axioms jReg_uniform_bound

end OMA.S_oeis_a000521


open scoped BigOperators Real MatrixGroups
open UpperHalfPlane
namespace OMA.S_oeis_a000521

noncomputable def fareyPhase (h k h' : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I * (-(h':ℂ)-(n:ℂ)*(h:ℂ)) / (k:ℂ))

theorem farey_pole_factorization (h k h' m : ℤ) (hb : h'*h+1=k*m)
    (hk : k ≠ 0) (τ : UpperHalfPlane) (n : ℕ) :
    let w := (τ:ℂ)-(h:ℂ)/(k:ℂ)
    Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*
      ((fareyMatrix h k h' m hb • τ : UpperHalfPlane):ℂ)) *
    Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)) =
    fareyPhase h k h' n *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/((k:ℂ)^2*w) -
        2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w) := by
  dsimp only
  rw [fareyMatrix_smul h k h' m hb hk τ, fareyPhase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private def phaseReindex (k : ℕ) : (ZMod k)ˣ ≃ (ZMod k)ˣ :=
  (Equiv.inv (ZMod k)ˣ).trans (Equiv.mulLeft (-1 : (ZMod k)ˣ))

private theorem phaseReindex_val (k : ℕ) (u : (ZMod k)ˣ) :
    (phaseReindex k u).val = -((u⁻¹ : (ZMod k)ˣ).val) := by
  simp [phaseReindex]

private theorem phaseReindex_inv_val (k : ℕ) (u : (ZMod k)ˣ) :
    ((phaseReindex k u)⁻¹ : (ZMod k)ˣ).val = -u.val := by
  simp [phaseReindex]

private theorem neg_lift_eq_inv {k : ℕ} (u : (ZMod k)ˣ) (h' : ℤ)
    (hh' : (h':ZMod k)*u.val = -1) :
    -(h':ZMod k) = (u⁻¹ : (ZMod k)ˣ).val := by
  have h := Units.mul_inv u
  linear_combination -(u⁻¹ : (ZMod k)ˣ).val * hh' + (h':ZMod k)*h

theorem fareyPhase_eq_character {k : ℕ} [NeZero k] (n : ℕ) (u : (ZMod k)ˣ)
    (h h' : ℤ) (hh : (h:ZMod k)=u.val) (hh' : (h':ZMod k)*u.val = -1) :
    fareyPhase h (k:ℤ) h' n =
      ZMod.stdAddChar (-(phaseReindex k u).val +
        (n:ZMod k)*((phaseReindex k u)⁻¹ : (ZMod k)ˣ).val) := by
  let j : ℤ := -h'-(n:ℤ)*h
  have hj : (j:ZMod k) = -(phaseReindex k u).val +
        (n:ZMod k)*((phaseReindex k u)⁻¹ : (ZMod k)ˣ).val := by
    simp only [j, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast, hh,
      phaseReindex_val, phaseReindex_inv_val, neg_neg]
    rw [neg_lift_eq_inv u h' hh']
    ring
  rw [← hj, ZMod.stdAddChar_coe, fareyPhase]
  push_cast [j]
  rfl

theorem sum_fareyPhases_eq_kloosterman {k : ℕ} [NeZero k] (n : ℕ)
    (h h' : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1) :
    (∑ u : (ZMod k)ˣ, fareyPhase (h u) (k:ℤ) (h' u) n) =
      JKloosterman.kloosterman (-1 : ZMod k) (n : ZMod k) := by
  simp_rw [fun u => fareyPhase_eq_character n u (h u) (h' u) (hh u) (hh' u)]
  unfold JKloosterman.kloosterman
  simp only [neg_one_mul]
  exact (phaseReindex k).sum_comp (fun v : (ZMod k)ˣ =>
    ZMod.stdAddChar (-v.val + (n:ZMod k)*((v⁻¹ : (ZMod k)ˣ).val)))

#print axioms farey_pole_factorization
#print axioms fareyPhase_eq_character
#print axioms sum_fareyPhases_eq_kloosterman

end OMA.S_oeis_a000521


open scoped MatrixGroups
open UpperHalfPlane
namespace OMA.S_oeis_a000521

theorem farey_integrand_split (h k h' m : ℤ) (hb : h'*h+1=k*m)
    (hk : k ≠ 0) (τ : UpperHalfPlane) (n : ℕ) :
    let w := (τ:ℂ)-(h:ℂ)/(k:ℂ)
    jUpper τ * Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)) =
    fareyPhase h k h' n *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/((k:ℂ)^2*w) -
        2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w) +
    jReg (fareyMatrix h k h' m hb • τ) *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)) := by
  dsimp only
  rw [← jUpper_farey h k h' m hb τ, jUpper_pole_split, add_mul]
  congr 1
  simpa only [neg_mul] using farey_pole_factorization h k h' m hb hk τ n

#print axioms farey_integrand_split
end OMA.S_oeis_a000521

open scoped BigOperators Real MatrixGroups
open UpperHalfPlane
namespace OMA.S_oeis_a000521

noncomputable def regularPhase (h k h' : ℤ) (m n : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I * ((m:ℂ)*(h':ℂ)-(n:ℂ)*(h:ℂ)) / (k:ℂ))

theorem farey_regular_mode (h k h' l : ℤ) (hb : h'*h+1=k*l)
    (hk : k ≠ 0) (τ : UpperHalfPlane) (m n : ℕ) :
    let w := (τ:ℂ)-(h:ℂ)/(k:ℂ)
    (Function.Periodic.qParam 1 ((fareyMatrix h k h' l hb • τ : UpperHalfPlane):ℂ))^m *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)) =
    regularPhase h k h' m n *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((k:ℂ)^2*w) -
        2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w) := by
  dsimp only
  rw [fareyMatrix_smul h k h' l hb hk τ, regularPhase]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem farey_regular_hasSum (h k h' l : ℤ) (hb : h'*h+1=k*l)
    (hk : k ≠ 0) (τ : UpperHalfPlane) (n : ℕ) :
    let w := (τ:ℂ)-(h:ℂ)/(k:ℂ)
    HasSum (fun m : ℕ => (a m:ℂ) * (regularPhase h k h' m n *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((k:ℂ)^2*w) -
        2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)))
      (jReg (fareyMatrix h k h' l hb • τ) *
        Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ))) := by
  dsimp only
  have H := (jReg_hasSum (fareyMatrix h k h' l hb • τ)).mul_right
    (Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)))
  have he (m : ℕ) :
      ((a m:ℂ) * (Function.Periodic.qParam 1 ((fareyMatrix h k h' l hb • τ : UpperHalfPlane):ℂ))^m) *
        Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)) =
      (a m:ℂ) * (regularPhase h k h' m n *
        Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((k:ℂ)^2*((τ:ℂ)-(h:ℂ)/(k:ℂ))) -
          2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*((τ:ℂ)-(h:ℂ)/(k:ℂ)))) := by
    rw [mul_assoc, farey_regular_mode h k h' l hb hk τ m n]
  simpa only [he] using H

theorem regularPhase_eq_character {k : ℕ} [NeZero k] (m n : ℕ) (u : (ZMod k)ˣ)
    (h h' : ℤ) (hh : (h:ZMod k)=u.val) (hh' : (h':ZMod k)*u.val = -1) :
    regularPhase h (k:ℤ) h' m n =
      ZMod.stdAddChar ((m:ZMod k)*(phaseReindex k u).val +
        (n:ZMod k)*((phaseReindex k u)⁻¹ : (ZMod k)ˣ).val) := by
  let j : ℤ := (m:ℤ)*h'-(n:ℤ)*h
  have hj : (j:ZMod k) = (m:ZMod k)*(phaseReindex k u).val +
        (n:ZMod k)*((phaseReindex k u)⁻¹ : (ZMod k)ˣ).val := by
    have hu := congrArg (fun v : ZMod k => -v) (neg_lift_eq_inv u h' hh')
    rw [neg_neg] at hu
    simp only [j, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hh,
      phaseReindex_val, phaseReindex_inv_val, ← hu]
    ring
  rw [← hj, ZMod.stdAddChar_coe, regularPhase]
  push_cast [j]
  rfl

theorem sum_regularPhases_eq_kloosterman {k : ℕ} [NeZero k] (m n : ℕ)
    (h h' : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1) :
    (∑ u : (ZMod k)ˣ, regularPhase (h u) (k:ℤ) (h' u) m n) =
      JKloosterman.kloosterman (m : ZMod k) (n : ZMod k) := by
  simp_rw [fun u => regularPhase_eq_character m n u (h u) (h' u) (hh u) (hh' u)]
  unfold JKloosterman.kloosterman
  exact (phaseReindex k).sum_comp (fun v : (ZMod k)ˣ =>
    ZMod.stdAddChar ((m:ZMod k)*v.val + (n:ZMod k)*((v⁻¹ : (ZMod k)ˣ).val)))

#print axioms farey_regular_hasSum
#print axioms sum_regularPhases_eq_kloosterman
end OMA.S_oeis_a000521


open scoped Interval BigOperators
namespace OMA.S_oeis_a000521

/-- After using common endpoints, a complete sum of phases factors out of the integrals. -/
theorem regular_core_integral {k : ℕ} [NeZero k] (m n : ℕ)
    (h h' : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1)
    (K : ℝ → ℂ) (A B : ℝ) :
    (∑ u : (ZMod k)ˣ, ∫ w in A..B, regularPhase (h u) (k:ℤ) (h' u) m n * K w) =
      JKloosterman.kloosterman (m : ZMod k) (n : ZMod k) * (∫ w in A..B, K w) := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_mul, sum_regularPhases_eq_kloosterman m n h h' hh hh']

private theorem sum_inv_eighth_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range N, (((i+1:ℕ):ℝ)^(-(1/8):ℝ))) ≤ (8/7:ℝ)*(N:ℝ)^(7/8:ℝ) := by
  let f (x : ℝ) := x^(-(1/8):ℝ)
  let a := N-1
  have hn : N = a+1 := by dsimp [a]; omega
  have H := AntitoneOn.sum_le_integral (x₀:=(1:ℝ)) (a:=a)
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-(1/8):ℝ) ≤ 0)).mono
      (show Set.Icc (1:ℝ) (1+(a:ℝ)) ⊆ Set.Ioi 0 from fun _ hx =>
        zero_lt_one.trans_le hx.1))
  have he : (1:ℝ)+(a:ℝ) = N := by exact_mod_cast (show 1+a=N by omega)
  rw [he] at H
  have hsum : (∑ i ∈ Finset.range N, f (i+1:ℕ)) =
    1 + ∑ i ∈ Finset.range a, f (1+((i+1:ℕ):ℝ)) := by
    conv_lhs => rw [hn, Finset.sum_range_succ']
    simp only [f, Nat.cast_one, Nat.zero_add, Real.one_rpow]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring_nf
  change (∑ i ∈ Finset.range N, f (i+1:ℕ)) ≤ _
  rw [hsum]
  refine (add_le_add_right H 1).trans ?_
  rw [integral_rpow (Or.inl (by norm_num : -1 < (-(1/8):ℝ)))]
  norm_num
  linarith

/-- Common-core summation estimate once the per-modulus bound C k^(-1/8)/N is available. -/
theorem regular_core_decay_bound (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 ≤ C)
    (R : ℕ → ℂ) (hR : ∀ i < N, ‖R i‖ ≤ (C/(N:ℝ))*(((i+1:ℕ):ℝ)^(-(1/8):ℝ))) :
    ‖∑ i ∈ Finset.range N, R i‖ ≤ (8/7:ℝ)*C*(N:ℝ)^(-(1/8):ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => hR i (Finset.mem_range.mp hi))).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_eighth_le N hN) (div_nonneg hC hN0.le)).trans_eq ?_
  have h : (N:ℝ)^(7/8:ℝ)/(N:ℝ) = (N:ℝ)^(-(1/8):ℝ) := by
    rw [← Real.rpow_sub_one hN0.ne']
    congr 1
    norm_num
  calc
    _ = (8/7:ℝ)*C*((N:ℝ)^(7/8:ℝ)/(N:ℝ)) := by ring
    _ = _ := by rw [h]

#print axioms regular_core_integral
#print axioms regular_core_decay_bound
end OMA.S_oeis_a000521


namespace OMA.S_oeis_a000521

/-- Mode decay after moving to height at least one half. -/
theorem regular_mode_norm_le (τ τ' : UpperHalfPlane) (m n : ℕ) (ht : (1/2:ℝ) ≤ τ'.im) :
    ‖(Function.Periodic.qParam 1 (τ':ℂ))^m *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ))‖ ≤
      Real.exp (2*Real.pi*(n:ℝ)*τ.im) * Real.exp (-Real.pi*(m:ℝ)) := by
  rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, div_one, ← Real.exp_nat_mul,
    Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh : (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)).re = 2*Real.pi*(n:ℝ)*τ.im := by
    change _ = 2*Real.pi*(n:ℝ)*(τ:ℂ).im
    simp [Complex.mul_re, Complex.mul_im]
  rw [hh]
  change (m:ℝ)*(-2*Real.pi*τ'.im)+2*Real.pi*(n:ℝ)*τ.im ≤ _
  nlinarith [mul_nonneg (show 0 ≤ Real.pi*(m:ℝ) by positivity)
    (show 0 ≤ τ'.im - 1/2 by linarith)]

#print axioms regular_mode_norm_le
end OMA.S_oeis_a000521


open scoped Interval
open MeasureTheory UpperHalfPlane
namespace OMA.S_oeis_a000521

private theorem abs_coeff_exp_summable :
    Summable (fun m : ℕ => ‖(a m:ℂ)‖ * (Real.exp (-Real.pi))^m) := by
  let r := Real.exp (-Real.pi)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hn : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ r from (Real.exp_pos _).le)]
    exact hr
  have H := ((summable_nat_add_iff 1).2 (qan_hasSum (r:ℂ) hn).summable).norm
  have H' := H.mul_right r⁻¹
  have he (m : ℕ) :
      ‖((PowerSeries.coeff (R:=ℤ) (m+1) qj : ℤ):ℂ) * (r:ℂ)^(m+1)‖ * r⁻¹ =
        ‖(a m:ℂ)‖ * r^m := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < r from Real.exp_pos _), pow_succ, mul_assoc, mul_assoc,
      mul_inv_cancel₀ (show r ≠ 0 from (Real.exp_pos _).ne'), mul_one, a]
  simpa only [he, r] using H'

theorem integral_tsum_of_uniform_summable_bound {A B : ℝ} (hab : A ≤ B)
    {F : ℕ → ℝ → ℂ} {b : ℕ → ℝ} (hs : Summable b)
    (hc : ∀ i, ContinuousOn (F i) (Set.Icc A B))
    (hb : ∀ i x, x ∈ Set.Icc A B → ‖F i x‖ ≤ b i) :
    (∫ x in A..B, ∑' i, F i x) = ∑' i, ∫ x in A..B, F i x := by
  have hi (i : ℕ) : Integrable (F i) (volume.restrict (Set.Ioc A B)) :=
    ((hc i).intervalIntegrable_of_Icc (μ:=volume) hab).1
  have hsum : Summable (fun i => ∫ x in Set.Ioc A B, ‖F i x‖) := by
    apply (hs.mul_right |B-A|).of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    intro i
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x => ‖F i x‖) (C:=b i) (a:=A) (b:=B) (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hh : x ∈ Set.Icc A B := by rw [Set.uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩
        exact hb i x hh)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hab
      (fun x => norm_nonneg (F i x))), intervalIntegral.integral_of_le hab] at H
    exact H
  simp only [intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hi hsum).symm

noncomputable def regularTerm (τ τ' : UpperHalfPlane) (n m : ℕ) : ℂ :=
  (a m:ℂ)*((Function.Periodic.qParam 1 (τ':ℂ))^m *
    Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ)))

/-- The regular Fourier expansion may be integrated term by term where the transformed
height is at least 1/2 and the original height is bounded. -/
theorem regular_integral_eq_tsum {A B Y : ℝ} (hab : A ≤ B) (n : ℕ)
    (τ τ' : ℝ → UpperHalfPlane)
    (hτ : ∀ x ∈ Set.Icc A B, (τ x).im ≤ Y)
    (hτ' : ∀ x ∈ Set.Icc A B, (1/2:ℝ) ≤ (τ' x).im)
    (hc : ∀ m, ContinuousOn (fun x => regularTerm (τ x) (τ' x) n m) (Set.Icc A B)) :
    (∫ x in A..B, jReg (τ' x) * Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ x:ℂ))) =
      ∑' m, ∫ x in A..B, regularTerm (τ x) (τ' x) n m := by
  let C := Real.exp (2*Real.pi*(n:ℝ)*Y)
  let b (m : ℕ) := C * (‖(a m:ℂ)‖ * (Real.exp (-Real.pi))^m)
  have hs : Summable b := abs_coeff_exp_summable.mul_left _
  have hb (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc A B) :
      ‖regularTerm (τ x) (τ' x) n m‖ ≤ b m := by
    unfold regularTerm
    rw [norm_mul]
    have hC : Real.exp (2*Real.pi*(n:ℝ)*(τ x).im) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ x hx) (by positivity))
    have hh := regular_mode_norm_le (τ x) (τ' x) m n (hτ' x hx)
    have h := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))
      (norm_nonneg (a m:ℂ))
    change _ ≤ C * (‖(a m:ℂ)‖ * (Real.exp (-Real.pi))^m)
    rw [← Real.exp_nat_mul, mul_comm (m:ℝ) (-Real.pi)]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using h
  have he (x : ℝ) : (∑' m, regularTerm (τ x) (τ' x) n m) =
      jReg (τ' x) * Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ x:ℂ)) := by
    simpa only [regularTerm, ← mul_assoc] using
      ((jReg_hasSum (τ' x)).mul_right
        (Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ x:ℂ)))).tsum_eq
  simp_rw [← he]
  exact integral_tsum_of_uniform_summable_bound hab hs hc hb

#print axioms regular_integral_eq_tsum
end OMA.S_oeis_a000521

open scoped Interval MatrixGroups
open UpperHalfPlane
namespace OMA.S_oeis_a000521

theorem regular_farey_integral_eq_tsum {A B y : ℝ} (hab : A ≤ B) (hy : 0 < y)
    (γ : SL(2, ℤ)) (n : ℕ)
    (ht : ∀ x ∈ Set.Icc A B, (1/2:ℝ) ≤ (γ • horTau y hy x).im) :
    (∫ x in A..B, jReg (γ • horTau y hy x) *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(horTau y hy x:ℂ))) =
      ∑' m, ∫ x in A..B, regularTerm (horTau y hy x) (γ • horTau y hy x) n m := by
  let τ := horTau y hy
  have hc : Continuous τ := by
    have h : Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*Complex.I) := by fun_prop
    exact UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr h
  have hc' : Continuous (fun x => γ • τ x) := hc.const_smul _
  refine regular_integral_eq_tsum (Y:=y) hab n τ (fun x => γ • τ x) ?_ ht ?_
  · intro x _
    change (((x:ℂ)+(y:ℂ)*Complex.I).im) ≤ y
    simp
  · intro m
    have hu : Continuous (fun x => ((τ x : UpperHalfPlane):ℂ)) := continuous_coe.comp hc
    have hv : Continuous (fun x => ((γ • τ x : UpperHalfPlane):ℂ)) := continuous_coe.comp hc'
    apply Continuous.continuousOn
    unfold regularTerm
    have hq := Function.Periodic.continuous_qParam (h:=1) |>.comp hv
    fun_prop

#print axioms regular_farey_integral_eq_tsum
end OMA.S_oeis_a000521


open scoped BigOperators
namespace JKloosterman

noncomputable def intervalHat {k : ℕ} [NeZero k] (I : Finset (ZMod k)) (r : ZMod k) : ℂ :=
  ∑ t ∈ I, ZMod.stdAddChar (-(r*t))

theorem intervalHat_inversion {k : ℕ} [NeZero k] (I : Finset (ZMod k)) (x : ZMod k) :
    (∑ r : ZMod k, intervalHat I r * ZMod.stdAddChar (r*x)) =
      (k:ℂ) * (if x ∈ I then 1 else 0) := by
  classical
  unfold intervalHat
  simp_rw [Finset.sum_mul, ← AddChar.map_add_eq_mul,
    show ∀ r t : ZMod k, -(r*t)+r*x=(x-t)*r by intros; ring]
  rw [Finset.sum_comm]
  simp_rw [stdChar_orthogonality, sub_eq_zero]
  simp

noncomputable def incompleteKloosterman {k : ℕ} [NeZero k]
    (I : Finset (ZMod k)) (a b : ZMod k) : ℂ :=
  ∑ u : (ZMod k)ˣ, if u.val ∈ I then ZMod.stdAddChar (a*u.val+b*(u⁻¹).val) else 0

theorem incompleteKloosterman_completion {k : ℕ} [NeZero k]
    (I : Finset (ZMod k)) (a b : ZMod k) :
    (k:ℂ) * incompleteKloosterman I a b =
       ∑ r : ZMod k, intervalHat I r * kloosterman (a+r) b := by
  classical
  unfold incompleteKloosterman kloosterman
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have E (r : ZMod k) : (a+r)*u.val+b*(u⁻¹).val = (r*u.val)+(a*u.val+b*(u⁻¹).val) := by ring
  simp_rw [E, AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.sum_mul, intervalHat_inversion]
  split_ifs <;> simp [mul_assoc]

theorem incompleteKloosterman_norm_le {k : ℕ} [NeZero k]
    (I : Finset (ZMod k)) (m n : ℕ) (hn : 0 < n) :
    ‖incompleteKloosterman I (m:ZMod k) (n:ZMod k)‖ ≤
      (2*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)) *
      ((∑ r : ZMod k, ‖intervalHat I r‖)/(k:ℝ)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have H := norm_sum_le Finset.univ (fun r : ZMod k => intervalHat I r *
    kloosterman ((m:ZMod k)+r) (n:ZMod k))
  rw [← incompleteKloosterman_completion, norm_mul, Complex.norm_natCast] at H
  have T (r : ZMod k) : ‖kloosterman ((m:ZMod k)+r) (n:ZMod k)‖ ≤
        2*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
      kloosterman_nat_bound k (m+r.val) n hn
  let C := 2*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)
  have D : (∑ r : ZMod k, ‖intervalHat I r * kloosterman ((m:ZMod k)+r) (n:ZMod k)‖) ≤
      ∑ r : ZMod k, ‖intervalHat I r‖ * C := by
    apply Finset.sum_le_sum
    intro r _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (T r) (norm_nonneg (intervalHat I r))
  have M := H.trans D
  rw [← Finset.sum_mul] at M
  calc
    _ ≤ ((∑ r : ZMod k, ‖intervalHat I r‖) * C)/(k:ℝ) :=
      (le_div_iff₀ hk).2 (by simpa only [mul_comm ‖incompleteKloosterman I _ _‖] using M)
    _ = _ := by change _ = C * _; ring

#print axioms intervalHat_inversion
#print axioms incompleteKloosterman_completion
#print axioms incompleteKloosterman_norm_le
end JKloosterman

open scoped BigOperators
namespace JKloosterman

noncomputable def cyclicInterval (k : ℕ) (s : ZMod k) (L : ℕ) : Finset (ZMod k) :=
  (Finset.range L).image (fun j : ℕ => s+(j:ZMod k))

private theorem intervalHat_cyclic {k : ℕ} [NeZero k] (s r : ZMod k) (L : ℕ) (hL : L ≤ k) :
    intervalHat (cyclicInterval k s L) r =
      ZMod.stdAddChar (-(r*s)) * (∑ j ∈ Finset.range L, (ZMod.stdAddChar (-r))^j) := by
  classical
  unfold intervalHat cyclicInterval
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(r*(s+(j:ZMod k))) = -(r*s)+j • (-r) by rw [nsmul_eq_mul]; ring,
      AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  · intro j hj l hl he
    have H := add_left_cancel he
    have hb (i : ℕ) (hi : i ∈ Finset.range L) : ((i:ZMod k).val) = i :=
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le hL)
    simpa only [hb j hj, hb l hl] using congrArg ZMod.val H

private theorem absSin_lower {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    2 * min x (1-x) ≤ |Real.sin (Real.pi*x)| := by
  have H (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) : 2*y ≤ Real.sin (Real.pi*y) := by
    have he := Real.le_sin_mul (x:=2*y) (by linarith) (by linarith)
    rwa [show Real.pi/2*(2*y) = Real.pi*y by ring] at he
  by_cases hh : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    exact (H x hx hh).trans (le_abs_self _)
  · rw [min_eq_right (by linarith)]
    have he : Real.sin (Real.pi*(1-x)) = Real.sin (Real.pi*x) := by
      rw [show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub]
    rw [← he]
    exact (H (1-x) (by linarith) (by linarith)).trans (le_abs_self _)

private theorem stdChar_sub_one_lower {k : ℕ} [NeZero k] (r : ZMod k) :
    4 * min (r.val:ℝ) ((k:ℝ)-r.val) / (k:ℝ) ≤ ‖ZMod.stdAddChar (-r) - 1‖ := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  let x : ℝ := (r.val:ℝ)/(k:ℝ)
  have he : ZMod.stdAddChar (-r) = Complex.exp (Complex.I * ((-2*Real.pi*x:ℝ):ℂ)) := by
    let j : ℤ := -(r.val:ℤ)
    have hc : (j:ZMod k) = -r := by simp [j]
    rw [← hc, ZMod.stdAddChar_coe j]
    congr 1
    unfold x j
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show (-2 * Real.pi * x)/2 = -(Real.pi*x) by ring, Real.sin_neg, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast (ZMod.val_lt r).le)
  have H := mul_le_mul_of_nonneg_left (absSin_lower hx hx1) (by norm_num : (0:ℝ) ≤ 2)
  have E : min x (1-x) = min (r.val:ℝ) ((k:ℝ)-r.val) / (k:ℝ) := by
    unfold x
    rw [show 1-(r.val:ℝ)/(k:ℝ) = ((k:ℝ)-r.val)/(k:ℝ) by field_simp]
    rcases le_total (r.val:ℝ) ((k:ℝ)-r.val) with hh | hh
    · rw [min_eq_left hh, min_eq_left (div_le_div_of_nonneg_right hh hk.le)]
    · rw [min_eq_right hh, min_eq_right (div_le_div_of_nonneg_right hh hk.le)]
  rw [E] at H
  rw [show 4 * min (r.val:ℝ) ((k:ℝ)-r.val) / (k:ℝ) =
    2 * (2 * (min (r.val:ℝ) ((k:ℝ)-r.val) / (k:ℝ))) by ring]
  exact H

private theorem char_norm {k : ℕ} [NeZero k] (r : ZMod k) : ‖ZMod.stdAddChar r‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem intervalHat_at_zero {k : ℕ} [NeZero k] (s : ZMod k) (L : ℕ) (hL : L ≤ k) :
    ‖intervalHat (cyclicInterval k s L) 0‖ ≤ (k:ℝ) := by
  rw [intervalHat_cyclic s 0 L hL]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, one_mul, Complex.norm_natCast]
  exact_mod_cast hL

private theorem intervalHat_nonzero_le {k : ℕ} [NeZero k] (s r : ZMod k) (hr : r ≠ 0)
    (L : ℕ) (hL : L ≤ k) :
    ‖intervalHat (cyclicInterval k s L) r‖ ≤
      (k:ℝ) / (2 * min (r.val:ℝ) ((k:ℝ)-r.val)) := by
  let z := ZMod.stdAddChar (-r)
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hr0 : (0:ℝ) < r.val := by exact_mod_cast (ZMod.val_pos.mpr hr)
  have hrk : (r.val:ℝ) < k := by exact_mod_cast ZMod.val_lt r
  let d := min (r.val:ℝ) ((k:ℝ)-r.val)
  have hd : 0 < d := lt_min hr0 (by linarith)
  have hD : 4*d/(k:ℝ) ≤ ‖z-1‖ := stdChar_sub_one_lower r
  have hz : ‖z‖ = 1 := char_norm _
  rw [intervalHat_cyclic s r L hL, norm_mul, char_norm, one_mul]
  change ‖∑ j ∈ Finset.range L, z^j‖ ≤ _
  have H := congrArg (fun w : ℂ => ‖w‖) (geom_sum_mul z L)
  rw [norm_mul] at H
  have H' : ‖z^L-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  have T := mul_le_mul_of_nonneg_left hD (norm_nonneg (∑ j ∈ Finset.range L, z^j))
  rw [H] at T
  have DD : 0 < 4*d/(k:ℝ) := by positivity
  have U := (le_div_iff₀ DD).2 (T.trans H')
  refine U.trans_eq ?_
  change (2:ℝ)/(4*d/(k:ℝ)) = (k:ℝ)/(2*d)
  field_simp
  ring

end JKloosterman

open scoped BigOperators Interval
namespace JKloosterman

private theorem harmonic_range_le (k : ℕ) [NeZero k] :
    (∑ j ∈ Finset.range k, (j:ℝ)⁻¹) ≤ 1 + Real.log (k:ℝ) := by
  let f (x : ℝ) := x⁻¹
  let a := k-1
  have hn : k = a+1 := by have := NeZero.pos k; dsimp [a]; omega
  have H := AntitoneOn.sum_le_integral (x₀:=(1:ℝ)) (a:=a)
    (antitoneOn_inv_pos.mono
      (show Set.Icc (1:ℝ) (1+(a:ℝ)) ⊆ Set.Ioi 0 from fun _ hx =>
        zero_lt_one.trans_le hx.1))
  have he : (1:ℝ)+(a:ℝ) = k := by exact_mod_cast (show 1+a=k by omega)
  rw [he] at H
  have hsum : (∑ j ∈ Finset.range k, (j:ℝ)⁻¹) ≤
    1 + ∑ j ∈ Finset.range a, f (1+((j+1:ℕ):ℝ)) := by
    conv_lhs => rw [hn, Finset.sum_range_succ']
    simp only [Nat.cast_zero, _root_.inv_zero, add_zero]
    cases a with
    | zero => simp
    | succ a =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.cast_one, inv_one]
      rw [add_comm]
      apply add_le_add_right
      calc
        _ = ∑ j ∈ Finset.range a, f (1+((j+1:ℕ):ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold f
          push_cast
          congr 1
          ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.le_succ a)) (fun _ _ _ => by unfold f; positivity)
  refine hsum.trans ((add_le_add_right H 1).trans_eq ?_)
  rw [integral_inv (by
    have HN : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
    rw [Set.uIcc_of_le HN]
    norm_num), div_one]

private theorem harmonic_zmod_le (k : ℕ) [NeZero k] :
    (∑ r : ZMod k, (r.val:ℝ)⁻¹) ≤ 1 + Real.log (k:ℝ) := by
  let e : ZMod k ≃ Fin k := (ZMod.finEquiv k).toEquiv.symm
  have he (r : ZMod k) : (e r).val = r.val := by
    cases k with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => rfl
  calc
    _ = ∑ r : ZMod k, (((e r).val:ℝ)⁻¹) := by simp only [he]
    _ = ∑ u : Fin k, ((u.val:ℝ)⁻¹) := e.sum_comp (fun u : Fin k => ((u.val:ℝ)⁻¹))
    _ = ∑ j ∈ Finset.range k, (j:ℝ)⁻¹ := Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℝ)⁻¹) k
    _ ≤ _ := harmonic_range_le k

theorem intervalHat_cyclic_l1_le {k : ℕ} [NeZero k] (s : ZMod k) (L : ℕ) (hL : L ≤ k) :
    (∑ r : ZMod k, ‖intervalHat (cyclicInterval k s L) r‖)/(k:ℝ) ≤
      8*(k:ℝ)^(1/8:ℝ) := by
  classical
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  let H : ZMod k → ℝ := fun r => (r.val:ℝ)⁻¹
  have hh (r : ZMod k) : ‖intervalHat (cyclicInterval k s L) r‖/(k:ℝ) ≤
      (if r=0 then (1:ℝ) else 0) + (H r+H (-r))/2 := by
    by_cases hr : r=0
    · subst r
      simpa [H, div_le_one hk] using intervalHat_at_zero s L hL
    · have hrv : (0:ℝ) < r.val := by exact_mod_cast ZMod.val_pos.mpr hr
      have hrv' : (r.val:ℝ) < k := by exact_mod_cast ZMod.val_lt r
      let : NeZero r := ⟨hr⟩
      have he : ((-r).val:ℝ) = (k:ℝ)-r.val := by
        rw [ZMod.val_neg_of_ne_zero r, Nat.cast_sub (ZMod.val_lt r).le]
      have hmin : 0 < min (r.val:ℝ) ((k:ℝ)-r.val) := lt_min hrv (by linarith)
      have Hb := div_le_div_of_nonneg_right (intervalHat_nonzero_le s r hr L hL) hk.le
      refine Hb.trans ?_
      rw [show (k:ℝ)/(2*min (r.val:ℝ) ((k:ℝ)-r.val))/(k:ℝ) =
          (min (r.val:ℝ) ((k:ℝ)-r.val))⁻¹ / 2 by
          field_simp]
      simp only [hr, if_false, zero_add, H, he]
      rcases le_total (r.val:ℝ) ((k:ℝ)-r.val) with h | h
      · rw [min_eq_left h]
        gcongr
        linarith [inv_nonneg.mpr (sub_nonneg.mpr hrv'.le)]
      · rw [min_eq_right h]
        gcongr
        linarith [inv_nonneg.mpr hrv.le]
  have eh : (∑ r : ZMod k, H (-r)) = ∑ r, H r := Equiv.sum_comp (Equiv.neg (ZMod k)) H
  have e0 : (∑ r : ZMod k, if r = 0 then (1:ℝ) else 0) = 1 := by simp
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun r _ => hh r)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, eh, e0]
  have hf := harmonic_zmod_le k
  have H1 : 0 < (k:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hk _
  have hlog := Real.log_le_sub_one_of_pos H1
  rw [Real.log_rpow hk] at hlog
  change _ ≤ _
  dsimp only [H]
  linarith

theorem incompleteKloosterman_cyclic_bound {k : ℕ} [NeZero k] (s : ZMod k)
    (L m n : ℕ) (hL : L ≤ k) (hn : 0 < n) :
    ‖incompleteKloosterman (cyclicInterval k s L) (m:ZMod k) (n:ZMod k)‖ ≤
      16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(7/8:ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  refine (incompleteKloosterman_norm_le (cyclicInterval k s L) m n hn).trans
    ((mul_le_mul_of_nonneg_left (intervalHat_cyclic_l1_le s L hL) (by positivity)).trans_eq ?_)
  rw [show (k:ℝ)^(7/8:ℝ) = (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(1/8:ℝ) by
    rw [← Real.rpow_add hk]; congr 1; norm_num]
  ring

#print axioms intervalHat_cyclic_l1_le
#print axioms incompleteKloosterman_cyclic_bound
end JKloosterman

namespace JKloosterman

theorem cyclicInterval_eq_int_image (k : ℕ) (a b : ℤ) :
    cyclicInterval k (a:ZMod k) (b+1-a).toNat =
      (Finset.Icc a b).image (fun t : ℤ => (t:ZMod k)) := by
  classical
  ext x
  simp only [cyclicInterval, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨a+(j:ℤ), ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t-a).toNat, by omega, ?_⟩
    have H : ((t-a).toNat:ℤ)=t-a := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, H]
    push_cast
    ring

theorem incompleteKloosterman_int_interval_bound {k : ℕ} [NeZero k]
    (a b : ℤ) (hab : b < a+(k:ℤ)) (m n : ℕ) (hn : 0 < n) :
    ‖incompleteKloosterman ((Finset.Icc a b).image (fun t : ℤ => (t:ZMod k)))
      (m:ZMod k) (n:ZMod k)‖ ≤ 16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(7/8:ℝ) := by
  rw [← cyclicInterval_eq_int_image]
  exact incompleteKloosterman_cyclic_bound _ _ m n (by omega) hn

#print axioms incompleteKloosterman_int_interval_bound
end JKloosterman


open scoped Interval
namespace OMA.S_oeis_a000521

private noncomputable def coreWidth (N k : ℕ) : ℝ := 1 / ((k:ℝ)*((k:ℝ)+N))
private noncomputable def coreY (N : ℕ) : ℝ := ((N:ℝ)^2)⁻¹
private noncomputable def coreKernel (N k n m : ℕ) (u : ℝ) : ℂ :=
  let w : ℂ := (u:ℂ)+(coreY N:ℂ)*Complex.I
  Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((k:ℂ)^2*w) -
        2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)

private theorem coreKernel_norm {N k n m : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (u : ℝ) (hu : |u| ≤ coreWidth N k) :
    ‖coreKernel N k n m u‖ ≤ Real.exp (2*Real.pi*(n:ℝ)) * (Real.exp (-Real.pi))^m := by
  let K := (k:ℝ)
  let L := (N:ℝ)
  let y := coreY N
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hKle : K ≤ L := by dsimp [K,L]; exact_mod_cast hkN
  have hL1 : 1 ≤ L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hy : 0 < y := by unfold y coreY; positivity
  have hy1 : y ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hL1
  have hwidth : coreWidth N k ≤ 1/(K*L) := by
    apply one_div_le_one_div_of_le (by positivity)
    change K*L ≤ K*(K+L)
    gcongr; linarith
  have hku : |K*u| ≤ L⁻¹ := by
    rw [abs_mul, abs_of_pos hK]
    calc
      _ ≤ K*(1/(K*L)) := mul_le_mul_of_nonneg_left (hu.trans hwidth) hK.le
      _ = _ := by field_simp
  have hky : K*y ≤ L⁻¹ := by
    calc
      _ ≤ L*y := mul_le_mul_of_nonneg_right hKle hy.le
      _ = _ := by unfold y coreY L; field_simp
  have hiy : (L⁻¹)^2 = y := by unfold y coreY L; rw [inv_pow]
  have h1 := sq_le_sq' (show -L⁻¹ ≤ K*u by linarith [(abs_le.mp hku).1]) (abs_le.mp hku).2
  have h2 := pow_le_pow_left₀ (show 0 ≤ K*y by positivity) hky 2
  have hgeom : K^2*(u^2+y^2) ≤ 2*y := by
    rw [hiy] at h1 h2
    nlinarith only [h1,h2]
  let w : ℂ := (u:ℂ)+(y:ℂ)*Complex.I
  have hwre : w.re = u := by simp [w, Complex.mul_re]
  have hwim : w.im = y := by simp [w, Complex.mul_im]
  have hk2 : ((K:ℂ)^2) = ((K^2:ℝ):ℂ) := by push_cast; rfl
  change ‖Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((K:ℂ)^2*w) -
    2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)‖ ≤ _
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hk2, Complex.sub_re, Complex.div_re, Complex.mul_re (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)) w]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
    hwre, hwim, mul_zero, zero_mul, sub_zero, zero_sub,
    add_zero, zero_add, Complex.normSq_apply]
  norm_num [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hd : 0 < (K^2*u)*(K^2*u)+(K^2*y)*(K^2*y) := by
    have H : 0 < K^2*y := by positivity
    nlinarith only [sq_nonneg (K^2*u), mul_pos H H]
  have hd' : (K^2*u)*(K^2*u)+(K^2*y)*(K^2*y) ≤ 2*y*K^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hgeom (sq_nonneg K)]
  have he : (- (2*Real.pi*(m:ℝ)) * (K^2*y)) /
      ((K^2*u)*(K^2*u)+(K^2*y)*(K^2*y)) ≤ -(m:ℝ)*Real.pi := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (m:ℝ)*Real.pi by positivity)]
  have hn := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ 2*Real.pi*(n:ℝ) by positivity)
  have he' : -(2*Real.pi*(m:ℝ)*(K^2*y)) /
      ((K^2*u)*(K^2*u)+(K^2*y)*(K^2*y)) ≤ -(m:ℝ)*Real.pi := by
    simpa only [neg_mul] using he
  linarith only [he', hn]

noncomputable def regularCommonCoreAt (N k n : ℕ) [NeZero k] : ℂ :=
  ∑' m : ℕ, (a m:ℂ) * (JKloosterman.kloosterman (m:ZMod k) (n:ZMod k) *
    (∫ u in -(coreWidth N k)..coreWidth N k, coreKernel N k n m u))

private noncomputable def coreC (n : ℕ) : ℝ :=
  4*(n:ℝ)*Real.exp (2*Real.pi*(n:ℝ)) * (∑' m : ℕ, ‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m)

theorem regularCommonCoreAt_bound {N k n : ℕ} [NeZero k] (hkN : k ≤ N) (hn : 0 < n) :
    ‖regularCommonCoreAt N k n‖ ≤
      coreC n / (N:ℝ) * ((k.divisors.card:ℝ) * (k:ℝ)^(-1/4:ℝ)) := by
  have hk := NeZero.pos k
  let A (m : ℕ) := ‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m
  let factor := 4*(n:ℝ)*Real.exp (2*Real.pi*(n:ℝ)) / (N:ℝ) *
    ((k.divisors.card:ℝ) * (k:ℝ)^(-1/4:ℝ))
  have hA : Summable A := abs_coeff_exp_summable
  have hb (m : ℕ) : ‖(a m:ℂ) * (JKloosterman.kloosterman (m:ZMod k) (n:ZMod k) *
    (∫ u in -(coreWidth N k)..coreWidth N k, coreKernel N k n m u))‖ ≤ factor * A m := by
    have hw : 0 ≤ coreWidth N k := by unfold coreWidth; positivity
    have HI := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=coreKernel N k n m) (a:= -(coreWidth N k)) (b:=coreWidth N k)
      (fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact coreKernel_norm hk hkN u (abs_le.mpr ⟨hu.1.le,hu.2⟩))
    rw [abs_of_nonneg (by linarith : 0 ≤ coreWidth N k - -(coreWidth N k))] at HI
    have hN0 : 0 < N := hk.trans_le hkN
    have hW : coreWidth N k ≤ 1/((k:ℝ)*(N:ℝ)) := by
      unfold coreWidth
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      linarith
    have hLen : coreWidth N k - -(coreWidth N k) ≤ 2/((k:ℝ)*(N:ℝ)) := by
      rw [show (2:ℝ)/((k:ℝ)*(N:ℝ)) = 2*(1/((k:ℝ)*(N:ℝ))) by ring]
      linarith
    have HI' := HI.trans (mul_le_mul_of_nonneg_left hLen
      (show 0 ≤ Real.exp (2*Real.pi*(n:ℝ)) * (Real.exp (-Real.pi))^m by positivity))
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (JKloosterman.kloosterman_nat_bound k m n hn)
      HI' (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
    have hp : (k:ℝ)^(3/4:ℝ) / (k:ℝ) = (k:ℝ)^(-1/4:ℝ) := by
      rw [← Real.rpow_sub_one (by positivity : (k:ℝ) ≠ 0)]
      congr 1; norm_num
    unfold factor A
    rw [← hp]
    ring
  have hf := hA.mul_left factor
  have hs := hf.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    ‖regularCommonCoreAt N k n‖ ≤ _ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := hs.tsum_le_tsum hb hf
    _ = _ := by rw [tsum_mul_left]; unfold factor coreC; ring

noncomputable def regularCommonCore (N n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, let : NeZero (i+1) := ⟨by omega⟩
    regularCommonCoreAt N (i+1) n

theorem regularCommonCore_bound (N n : ℕ) (hN : 0 < N) (hn : 0 < n) :
    ‖regularCommonCore N n‖ ≤ 81 * coreC n * (N:ℝ)^(-1/8:ℝ) := by
  have hN' : (0:ℝ) < N := by positivity
  have hC : 0 ≤ coreC n := by unfold coreC; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) : let : NeZero (i+1) := ⟨by omega⟩
      ‖regularCommonCoreAt N (i+1) n‖ ≤
        (coreC n / (N:ℝ) * (N:ℝ)^(7/8:ℝ)) * JDivisorCore.v (i+1) := by
    let k := i+1
    let : NeZero k := ⟨by omega⟩
    have hkN : k ≤ N := by have := Finset.mem_range.mp hi; omega
    refine (regularCommonCoreAt_bound (k:=k) hkN hn).trans ?_
    have hk : (0:ℝ) < k := by positivity
    have hpow : (k:ℝ)^(-1/4:ℝ) = (k:ℝ)^(7/8:ℝ)*(k:ℝ)^(-9/8:ℝ) := by
      rw [← Real.rpow_add hk]
      congr 1; norm_num
    rw [hpow]
    unfold JDivisorCore.v JDivisorCore.w
    have hkn : (k:ℝ)^(7/8:ℝ) ≤ (N:ℝ)^(7/8:ℝ) :=
      Real.rpow_le_rpow hk.le (by exact_mod_cast hkN) (by norm_num)
    calc
      _ = (coreC n / (N:ℝ) * (k:ℝ)^(7/8:ℝ)) *
          ((k.divisors.card:ℝ)*(k:ℝ)^(-9/8:ℝ)) := by ring
      _ ≤ _ := by gcongr
  unfold regularCommonCore
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (JDivisorCore.upper N) (by positivity)).trans_eq ?_
  have hpow : (N:ℝ)^(7/8:ℝ) / (N:ℝ) = (N:ℝ)^(-1/8:ℝ) := by
    rw [← Real.rpow_sub_one hN'.ne']
    congr 1; norm_num
  rw [← hpow]
  ring

#print axioms regularCommonCoreAt_bound
#print axioms regularCommonCore_bound
end OMA.S_oeis_a000521

open scoped Interval
open Filter
namespace OMA.S_oeis_a000521

theorem regularCommonCoreAt_eq_phaseIntegrals {N k n : ℕ} [NeZero k] (hkN : k ≤ N)
    (h h' : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1) :
    regularCommonCoreAt N k n =
      ∑ v : (ZMod k)ˣ, ∑' m : ℕ, (a m:ℂ) *
        (∫ u in -(coreWidth N k)..coreWidth N k,
          regularPhase (h v) (k:ℤ) (h' v) m n * coreKernel N k n m u) := by
  let F (v : (ZMod k)ˣ) (m : ℕ) := (a m:ℂ) *
    (∫ u in -(coreWidth N k)..coreWidth N k,
       regularPhase (h v) (k:ℤ) (h' v) m n * coreKernel N k n m u)
  have hw : 0 ≤ coreWidth N k := by unfold coreWidth; positivity
  have hs (v : (ZMod k)ˣ) : Summable (F v) := by
    apply Summable.of_norm
    apply (abs_coeff_exp_summable.mul_left
      (Real.exp (2*Real.pi*(n:ℝ)) * (2*coreWidth N k))).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    have hnorm : ‖regularPhase (h v) (k:ℤ) (h' v) m n‖ = 1 := by
      unfold regularPhase
      rw [Complex.norm_exp]
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    have HI := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun u => regularPhase (h v) (k:ℤ) (h' v) m n * coreKernel N k n m u)
      (a:= -(coreWidth N k)) (b:=coreWidth N k)
      (fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        rw [norm_mul, hnorm, one_mul]
        exact coreKernel_norm (NeZero.pos k) hkN u (abs_le.mpr ⟨hu.1.le,hu.2⟩))
    rw [abs_of_nonneg (by linarith : 0 ≤ coreWidth N k - -(coreWidth N k))] at HI
    unfold F
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left HI (norm_nonneg _)).trans_eq ?_
    ring
  change _ = ∑ v, ∑' m, F v m
  rw [← Summable.tsum_finsetSum (fun v _ => hs v)]
  unfold regularCommonCoreAt
  congr 1
  funext m
  simp only [F, ← Finset.mul_sum, regular_core_integral m n h h' hh hh']

theorem regularCommonCore_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => regularCommonCore N n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  have H := h.const_mul (81*coreC n)
  simp only [mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (1:ℕ)).mono fun N hN => by simpa only [Function.comp_apply, neg_div] using regularCommonCore_bound N n (by omega) hn)

#print axioms regularCommonCoreAt_eq_phaseIntegrals
#print axioms regularCommonCore_tendsto_zero
end OMA.S_oeis_a000521


open scoped Interval
open Set MeasureTheory
namespace JFareyEdge

noncomputable def denLift {k : ℕ} (N : ℤ) (x : ZMod k) : ℤ :=
  N - (N - (x.val:ℤ)) % (k:ℤ)

theorem denLift_mem {k : ℕ} [NeZero k] (N : ℤ) (x : ZMod k) :
    N+1-(k:ℤ) ≤ denLift N x ∧ denLift N x ≤ N := by
  have hk : (0:ℤ) < k := by exact_mod_cast NeZero.pos k
  have h0 := Int.emod_nonneg (N - (x.val:ℤ)) hk.ne'
  have h1 := Int.emod_lt_of_pos (N - (x.val:ℤ)) hk
  unfold denLift
  omega

theorem denLift_cast {k : ℕ} [NeZero k] (N : ℤ) (x : ZMod k) :
    (denLift N x:ZMod k) = x := by
  let z : ℤ := N-(x.val:ℤ)
  have he : denLift N x = (x.val:ℤ)+(k:ℤ)*(z/(k:ℤ)) := by
    have H := Int.emod_add_mul_ediv z (k:ℤ)
    unfold denLift z at *
    omega
  rw [he]
  simp

theorem denLift_unique {k : ℕ} [NeZero k] (N : ℤ) (x : ZMod k) (t : ℤ)
    (ht : N+1-(k:ℤ) ≤ t ∧ t ≤ N) (hx : (t:ZMod k) = x) : denLift N x = t := by
  have hk : (0:ℤ) < k := by exact_mod_cast NeZero.pos k
  have he : ((N-t:ℤ):ZMod k) = ((N-(x.val:ℤ):ℤ):ZMod k) := by
    push_cast
    rw [hx, ZMod.natCast_zmod_val]
  have hm := (ZMod.intCast_eq_intCast_iff' _ _ k).mp he
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
  unfold denLift
  omega

noncomputable def upperDen (k : ℕ) (u : ℝ) : ℤ := ⌊1/((k:ℝ)*u)-(k:ℝ)⌋

noncomputable def activeRight (k : ℕ) (N : ℤ) (u : ℝ) : Finset (ZMod k) :=
  (Finset.Icc (N+1-(k:ℤ)) (min N (upperDen k u))).image (fun t : ℤ => (t:ZMod k))

noncomputable def activeLeft (k : ℕ) (N : ℤ) (u : ℝ) : Finset (ZMod k) :=
  (Finset.Icc (-min N (upperDen k u)) (-(N+1-(k:ℤ)))).image (fun t : ℤ => (t:ZMod k))

noncomputable def edgeWidth (k : ℕ) (d : ℤ) : ℝ := 1/((k:ℝ)*((k:ℝ)+d))

private theorem edgeWidth_iff {k : ℕ} [NeZero k] {d : ℤ} {u : ℝ}
    (hd : (0:ℤ) ≤ d) (hu : 0 < u) : u ≤ edgeWidth k d ↔ d ≤ upperDen k u := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  unfold upperDen edgeWidth
  rw [Int.le_floor, le_sub_iff_add_le,
    le_div_iff₀ (mul_pos hk hu), le_div_iff₀ (mul_pos hk (by positivity))]
  constructor <;> intro H <;> convert H using 1 <;> ring

theorem mem_activeRight {N k : ℕ} [NeZero k] (hkN : k ≤ N) (x : ZMod k)
    {u : ℝ} (hu : 0 < u) :
    x ∈ activeRight k (N:ℤ) u ↔ u ≤ edgeWidth k (denLift (N:ℤ) x) := by
  classical
  have H := denLift_mem (N:ℤ) x
  have hkN' : (k:ℤ) ≤ N := by exact_mod_cast hkN
  rw [edgeWidth_iff (by omega) hu]
  simp only [activeRight, Finset.mem_image, Finset.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨t, ⟨ht, htN, htB⟩, hx⟩
    rwa [denLift_unique (N:ℤ) x t ⟨ht,htN⟩ hx]
  · intro h
    exact ⟨denLift (N:ℤ) x, ⟨H.1,H.2,h⟩, denLift_cast _ _⟩

theorem mem_activeLeft {N k : ℕ} [NeZero k] (hkN : k ≤ N) (x : ZMod k)
    {u : ℝ} (hu : 0 < u) :
    x ∈ activeLeft k (N:ℤ) u ↔ u ≤ edgeWidth k (denLift (N:ℤ) (-x)) := by
  classical
  have H := denLift_mem (N:ℤ) (-x)
  have hkN' : (k:ℤ) ≤ N := by exact_mod_cast hkN
  rw [edgeWidth_iff (by omega) hu]
  simp only [activeLeft, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht, htN⟩, hx⟩
    have hh : ((-t:ℤ):ZMod k) = -x := by simp [hx]
    rw [denLift_unique (N:ℤ) (-x) (-t) ⟨by omega, by omega⟩ hh]
    omega
  · intro h
    refine ⟨-denLift (N:ℤ) (-x), ⟨by omega, by omega⟩, ?_⟩
    simp [denLift_cast]

theorem edgeWidth_mem {k N : ℕ} [NeZero k] (hkN : k ≤ N) (x : ZMod k) :
    edgeWidth k (denLift (N:ℤ) x) ∈ Set.Icc (edgeWidth k (N:ℤ))
      (edgeWidth k ((N:ℤ)+1-k)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hN : (k:ℤ) ≤ N := by exact_mod_cast hkN
  have H := denLift_mem (N:ℤ) x
  have hd0 : (0:ℝ) ≤ (denLift (N:ℤ) x:ℤ) := by exact_mod_cast (show 0 ≤ denLift (N:ℤ) x by omega)
  have hl0 : (0:ℝ) ≤ ((N:ℤ)+1-k:ℤ) := by exact_mod_cast (show (0:ℤ) ≤ (N:ℤ)+1-k by omega)
  have hl : (((N:ℤ)+1-k:ℤ):ℝ) ≤ (denLift (N:ℤ) x:ℤ) := by exact_mod_cast H.1
  have hr : ((denLift (N:ℤ) x:ℤ):ℝ) ≤ ((N:ℤ):ℝ) := by exact_mod_cast H.2
  constructor <;> unfold edgeWidth <;> apply one_div_le_one_div_of_le (by positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hr _) hk.le
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hl _) hk.le

#print axioms mem_activeRight
#print axioms mem_activeLeft
end JFareyEdge

open scoped Interval
open Set MeasureTheory
namespace JFareyEdge

noncomputable def edgeSide (left : Bool) {k : ℕ} (x : ZMod k) : ZMod k :=
  if left then -x else x

noncomputable def active (left : Bool) (k : ℕ) (N : ℤ) (u : ℝ) : Finset (ZMod k) :=
  if left then activeLeft k N u else activeRight k N u

private theorem mem_active {N k : ℕ} [NeZero k] (hkN : k ≤ N) (left : Bool) (x : ZMod k)
    {u : ℝ} (hu : 0 < u) :
    x ∈ active left k (N:ℤ) u ↔ u ≤ edgeWidth k (denLift (N:ℤ) (edgeSide left x)) := by
  cases left
  · exact mem_activeRight hkN x hu
  · exact mem_activeLeft hkN x hu

theorem finite_edge_exchange {k N : ℕ} [NeZero k] (hkN : k ≤ N) (left : Bool)
    (w : (ZMod k)ˣ → ℂ) (F : ℝ → ℂ)
    (hF : IntervalIntegrable F volume (edgeWidth k (N:ℤ)) (edgeWidth k ((N:ℤ)+1-k))) :
    (∑ x : (ZMod k)ˣ, ∫ u in edgeWidth k (N:ℤ)..edgeWidth k (denLift (N:ℤ) (edgeSide left x.val)), w x * F u) =
      ∫ u in edgeWidth k (N:ℤ)..edgeWidth k ((N:ℤ)+1-k),
        (∑ x : (ZMod k)ˣ, if x.val ∈ active left k (N:ℤ) u then w x else 0)*F u := by
  classical
  let A := edgeWidth k (N:ℤ)
  let B := edgeWidth k ((N:ℤ)+1-k)
  let E (x : (ZMod k)ˣ) := edgeWidth k (denLift (N:ℤ) (edgeSide left x.val))
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hA : 0 < A := by unfold A edgeWidth; positivity
  have hAB : A ≤ B := (edgeWidth_mem hkN (0 : ZMod k)).1.trans (edgeWidth_mem hkN (0 : ZMod k)).2
  let G (x : (ZMod k)ˣ) : ℝ → ℂ := (Set.Iic (E x)).indicator (fun u => w x * F u)
  have hG (x : (ZMod k)ˣ) : IntervalIntegrable (G x) volume A B := by
    have H := hF.const_mul (w x)
    exact ⟨H.1.indicator measurableSet_Iic, H.2.indicator measurableSet_Iic⟩
  have hg (x : (ZMod k)ˣ) :
      (∫ u in A..B, G x u) = ∫ u in A..E x, w x*F u :=
    intervalIntegral.integral_indicator (edgeWidth_mem hkN (edgeSide left x.val))
  change (∑ x : (ZMod k)ˣ, ∫ u in A..E x, w x*F u) = ∫ u in A..B, _
  simp_rw [← hg]
  rw [← intervalIntegral.integral_finsetSum (fun x _ => hG x)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hAB] at hu
  dsimp only
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have he := mem_active hkN left x.val (hA.trans_le hu.1)
  simp only [G, Set.indicator, Set.mem_Iic, E]
  by_cases hh : x.val ∈ active left k (N:ℤ) u
  · simp [hh, he.mp hh]
  · have hh' : ¬ u ≤ edgeWidth k (denLift (N:ℤ) (edgeSide left x.val)) := fun H => hh (he.mpr H)
    simp [hh, hh']

theorem edge_left_reflect (A D : ℝ) (F : ℝ → ℂ) :
    (∫ u in -D.. -A, F u) = ∫ u in A..D, F (-u) := by
  symm
  exact intervalIntegral.integral_comp_neg (f:=F) (a:=A) (b:=D)

theorem edge_active_bound {N k : ℕ} [NeZero k] (left : Bool) (u : ℝ) (m n : ℕ) (hn : 0 < n) :
    ‖JKloosterman.incompleteKloosterman (active left k (N:ℤ) u) (m:ZMod k) (n:ZMod k)‖ ≤
      16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(7/8:ℝ) := by
  cases left
  · exact JKloosterman.incompleteKloosterman_int_interval_bound _ _ (by have := min_le_left (N:ℤ) (upperDen k u); omega) m n hn
  · exact JKloosterman.incompleteKloosterman_int_interval_bound _ _ (by have := min_le_left (N:ℤ) (upperDen k u); omega) m n hn

theorem edge_mode_bound {N k : ℕ} [NeZero k] (hkN : k ≤ N) (left : Bool)
    (m n : ℕ) (hn : 0 < n) (F : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hF : IntervalIntegrable F volume (edgeWidth k (N:ℤ)) (edgeWidth k ((N:ℤ)+1-k)))
    (hMF : ∀ u ∈ Set.Icc (edgeWidth k (N:ℤ)) (edgeWidth k ((N:ℤ)+1-k)), ‖F u‖ ≤ M) :
    ‖∑ x : (ZMod k)ˣ, ∫ u in edgeWidth k (N:ℤ)..edgeWidth k (denLift (N:ℤ) (edgeSide left x.val)),
      ZMod.stdAddChar ((m:ZMod k)*x.val+(n:ZMod k)*(x⁻¹).val)*F u‖ ≤
      (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ)*M := by
  let A := edgeWidth k (N:ℤ)
  let B := edgeWidth k ((N:ℤ)+1-k)
  have hAB : A ≤ B := (edgeWidth_mem hkN (0 : ZMod k)).1.trans (edgeWidth_mem hkN (0 : ZMod k)).2
  have hA : 0 ≤ A := by unfold A edgeWidth; positivity
  have hN0 : 0 < N := (NeZero.pos k).trans_le hkN
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hB : B ≤ 1/((k:ℝ)*(N:ℝ)) := by
    unfold B edgeWidth
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ hk.le
    linarith
  rw [finite_edge_exchange hkN left _ F hF]
  change ‖∫ u in A..B, JKloosterman.incompleteKloosterman (active left k (N:ℤ) u)
    (m:ZMod k) (n:ZMod k)*F u‖ ≤ _
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun u => JKloosterman.incompleteKloosterman (active left k (N:ℤ) u)
      (m:ZMod k) (n:ZMod k)*F u) (a:=A) (b:=B) (fun u hu => by
      rw [Set.uIoc_of_le hAB] at hu
      rw [norm_mul]
      exact mul_le_mul (edge_active_bound left u m n hn) (hMF u ⟨hu.1.le,hu.2⟩)
        (norm_nonneg _) (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at H
  refine H.trans ((mul_le_mul_of_nonneg_left (show B-A ≤ 1/((k:ℝ)*(N:ℝ)) by linarith)
    (by positivity)).trans_eq ?_)
  rw [show (k:ℝ)^(-1/8:ℝ) = (k:ℝ)^(7/8:ℝ)/(k:ℝ) by
    rw [← Real.rpow_sub_one hk.ne']; congr 1; norm_num]
  ring

#print axioms finite_edge_exchange
#print axioms edge_mode_bound
end JFareyEdge

open scoped Interval
open Set MeasureTheory
namespace OMA.S_oeis_a000521
private theorem edgeKernel_norm {N k n m : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (u : ℝ) (hu : |u| ≤ 1/((k:ℝ)*(N:ℝ))) :
    ‖coreKernel N k n m u‖ ≤ Real.exp (2*Real.pi*(n:ℝ)) * (Real.exp (-Real.pi))^m := by
  let K := (k:ℝ)
  let L := (N:ℝ)
  let y := coreY N
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hKle : K ≤ L := by dsimp [K,L]; exact_mod_cast hkN
  have hL1 : 1 ≤ L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hy : 0 < y := by unfold y coreY; positivity
  have hy1 : y ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hL1
  have hku : |K*u| ≤ L⁻¹ := by
    rw [abs_mul, abs_of_pos hK]
    calc
      _ ≤ K*(1/(K*L)) := mul_le_mul_of_nonneg_left hu hK.le
      _ = _ := by field_simp
  have hky : K*y ≤ L⁻¹ := by
    calc
      _ ≤ L*y := mul_le_mul_of_nonneg_right hKle hy.le
      _ = _ := by unfold y coreY L; field_simp
  have hiy : (L⁻¹)^2 = y := by unfold y coreY L; rw [inv_pow]
  have h1 := sq_le_sq' (show -L⁻¹ ≤ K*u by linarith [(abs_le.mp hku).1]) (abs_le.mp hku).2
  have h2 := pow_le_pow_left₀ (show 0 ≤ K*y by positivity) hky 2
  have hgeom : K^2*(u^2+y^2) ≤ 2*y := by
    rw [hiy] at h1 h2
    nlinarith only [h1,h2]
  let w : ℂ := (u:ℂ)+(y:ℂ)*Complex.I
  have hwre : w.re = u := by simp [w, Complex.mul_re]
  have hwim : w.im = y := by simp [w, Complex.mul_im]
  have hk2 : ((K:ℂ)^2) = ((K^2:ℝ):ℂ) := by push_cast; rfl
  change ‖Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(m:ℂ)/((K:ℂ)^2*w) -
    2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)‖ ≤ _
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hk2, Complex.sub_re, Complex.div_re, Complex.mul_re (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)) w]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
    hwre, hwim, mul_zero, zero_mul, sub_zero, zero_sub,
    add_zero, zero_add, Complex.normSq_apply]
  norm_num [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hd : 0 < (K^2*u)*(K^2*u)+(K^2*y)*(K^2*y) := by
    have H : 0 < K^2*y := by positivity
    nlinarith only [sq_nonneg (K^2*u), mul_pos H H]
  have hd' : (K^2*u)*(K^2*u)+(K^2*y)*(K^2*y) ≤ 2*y*K^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hgeom (sq_nonneg K)]
  have he : (- (2*Real.pi*(m:ℝ)) * (K^2*y)) /
      ((K^2*u)*(K^2*u)+(K^2*y)*(K^2*y)) ≤ -(m:ℝ)*Real.pi := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (m:ℝ)*Real.pi by positivity)]
  have hn := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ 2*Real.pi*(n:ℝ) by positivity)
  have he' : -(2*Real.pi*(m:ℝ)*(K^2*y)) /
      ((K^2*u)*(K^2*u)+(K^2*y)*(K^2*y)) ≤ -(m:ℝ)*Real.pi := by
    simpa only [neg_mul] using he
  linarith only [he', hn]


private theorem upper_edge_le {k N : ℕ} [NeZero k] (hkN : k ≤ N) :
    JFareyEdge.edgeWidth k ((N:ℤ)+1-k) ≤ 1/((k:ℝ)*(N:ℝ)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hN0 : 0 < N := (NeZero.pos k).trans_le hkN
  unfold JFareyEdge.edgeWidth
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hk.le
  linarith

noncomputable def regularEdgeModeAt (left : Bool) (N k n m : ℕ) [NeZero k] : ℂ :=
  ∑ x : (ZMod k)ˣ, ∫ u in JFareyEdge.edgeWidth k (N:ℤ)..
    JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (JFareyEdge.edgeSide left x.val)),
    ZMod.stdAddChar ((m:ZMod k)*x.val+(n:ZMod k)*(x⁻¹).val) *
      coreKernel N k n m (if left then -u else u)

theorem regularEdgeModeAt_bound (left : Bool) {N k n : ℕ} [NeZero k]
    (hkN : k ≤ N) (hn : 0 < n) (m : ℕ) :
    ‖regularEdgeModeAt left N k n m‖ ≤
      (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ) *
      (Real.exp (2*Real.pi*(n:ℝ)) * (Real.exp (-Real.pi))^m) := by
  have hk := NeZero.pos k
  have hN := hk.trans_le hkN
  have hy : 0 < coreY N := by unfold coreY; positivity
  have hnon (u : ℝ) : ((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 := by
    intro he
    have H := congrArg Complex.im he
    simp [Complex.mul_im] at H
    exact hy.ne' H
  have hcont : Continuous (coreKernel N k n m) := by
    unfold coreKernel
    dsimp only
    have hh (u : ℝ) : ((k:ℂ)^2)*((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) (hnon u)
    fun_prop (disch := assumption)
  have hc : Continuous (fun u : ℝ => coreKernel N k n m (if left then -u else u)) := by
    cases left
    · exact hcont
    · exact hcont.comp continuous_neg
  have hab := (JFareyEdge.edgeWidth_mem hkN (0 : ZMod k)).1.trans (JFareyEdge.edgeWidth_mem hkN (0 : ZMod k)).2
  unfold regularEdgeModeAt
  refine JFareyEdge.edge_mode_bound hkN left m n hn _ _ (by positivity)
    (hc.continuousOn.intervalIntegrable_of_Icc hab) ?_
  intro u hu
  have hA : 0 ≤ JFareyEdge.edgeWidth k (N:ℤ) := by unfold JFareyEdge.edgeWidth; positivity
  have hu0 : 0 ≤ u := hA.trans hu.1
  apply edgeKernel_norm hk hkN
  rw [show |(if left then -u else u)| = u by cases left <;> simp [abs_of_nonneg hu0] ]
  exact hu.2.trans (upper_edge_le hkN)

#print axioms regularEdgeModeAt_bound
end OMA.S_oeis_a000521

open scoped Interval
namespace OMA.S_oeis_a000521

theorem regularEdgeModeAt_eq_farey {N k : ℕ} [NeZero k] (left : Bool) (n m : ℕ)
    (h h' d : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k) = u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1)
    (hd : ∀ u, (N:ℤ)+1-k ≤ d u ∧ d u ≤ (N:ℤ))
    (hres : ∀ u, (d u:ZMod k) = JFareyEdge.edgeSide left (h' u:ZMod k)) :
    regularEdgeModeAt left N k n m =
      ∑ u : (ZMod k)ˣ,
        if left then
          ∫ v in -(JFareyEdge.edgeWidth k (d u)).. -(JFareyEdge.edgeWidth k (N:ℤ)),
            regularPhase (h u) (k:ℤ) (h' u) m n * coreKernel N k n m v
        else
          ∫ v in JFareyEdge.edgeWidth k (N:ℤ)..JFareyEdge.edgeWidth k (d u),
            regularPhase (h u) (k:ℤ) (h' u) m n * coreKernel N k n m v := by
  classical
  unfold regularEdgeModeAt
  refine ((phaseReindex k).sum_comp _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro u _
  have H := congrArg (fun z : ZMod k => -z) (neg_lift_eq_inv u (h' u) (hh' u))
  rw [neg_neg, ← phaseReindex_val] at H
  have he := JFareyEdge.denLift_unique (N:ℤ)
    (JFareyEdge.edgeSide left (phaseReindex k u).val) (d u) (hd u) (by rw [← H]; exact hres u)
  rw [he, ← regularPhase_eq_character m n u (h u) (h' u) (hh u) (hh' u)]
  cases left
  · rfl
  · symm
    exact JFareyEdge.edge_left_reflect _ _ _

#print axioms regularEdgeModeAt_eq_farey
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521

noncomputable def regularEdgeAt (left : Bool) (N k n : ℕ) [NeZero k] : ℂ :=
  ∑' m : ℕ, (a m:ℂ) * regularEdgeModeAt left N k n m

theorem regularEdgeAt_bound (left : Bool) {N k n : ℕ} [NeZero k]
    (hkN : k ≤ N) (hn : 0 < n) :
    ‖regularEdgeAt left N k n‖ ≤
      (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ) *
      (Real.exp (2*Real.pi*(n:ℝ)) * (∑' m : ℕ, ‖(a m:ℂ)‖ * (Real.exp (-Real.pi))^m)) := by
  let A (m : ℕ) := ‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m
  let F := (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ) * Real.exp (2*Real.pi*(n:ℝ))
  have hs : Summable A := abs_coeff_exp_summable
  have hh (m : ℕ) : ‖(a m:ℂ) * regularEdgeModeAt left N k n m‖ ≤ F*A m := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (regularEdgeModeAt_bound left hkN hn m) (norm_nonneg _)).trans_eq ?_
    unfold F A
    ring
  have H := hs.mul_left F
  have HA := H.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  calc
    ‖regularEdgeAt left N k n‖ ≤ _ := norm_tsum_le_tsum_norm HA
    _ ≤ _ := HA.tsum_le_tsum hh H
    _ = _ := by rw [tsum_mul_left]; unfold F A; ring

#print axioms regularEdgeAt_bound
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521

theorem farey_neighbor_residue_of_det {k : ℕ} (left : Bool) (u : (ZMod k)ˣ)
    (h h' d e : ℤ) (hh : (h:ZMod k) = u.val)
    (hh' : (h':ZMod k)*u.val = -1)
    (hdet : d*h = (k:ℤ)*e + (if left then 1 else -1)) :
    (d:ZMod k) = JFareyEdge.edgeSide left (h':ZMod k) := by
  have H := congrArg (fun z : ℤ => (z:ZMod k)) hdet
  have H' : (d:ZMod k)*u.val = JFareyEdge.edgeSide left (h':ZMod k)*u.val := by
    cases left
    · simpa [hh, hh', JFareyEdge.edgeSide] using H
    · simpa [hh, hh', JFareyEdge.edgeSide, neg_mul] using H
  have H'' := congrArg (fun z : ZMod k => z*(u⁻¹ : (ZMod k)ˣ).val) H'
  simpa only [mul_assoc, Units.mul_inv, mul_one] using H''

#print axioms farey_neighbor_residue_of_det
end OMA.S_oeis_a000521

open scoped Interval
open MeasureTheory
namespace JFareyEdge

theorem integral_split_edges (F : ℝ → ℂ) {L A R : ℝ}
    (hL : A ≤ L) (hA : 0 ≤ A) (hR : A ≤ R)
    (hF : IntervalIntegrable F volume (-L) R) :
    (∫ u in -L..R, F u) =
      (∫ u in -L.. -A, F u) + (∫ u in -A..A, F u) + (∫ u in A..R, F u) := by
  have H (a b : ℝ) (ha : -L ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
      IntervalIntegrable F volume a b := by
    exact hF.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -L ≤ R)]
      exact Set.Icc_subset_Icc ha hb)
  have hl := H (-L) (-A) le_rfl (by linarith) (by linarith)
  have hm := H (-A) A (by linarith) (by linarith) hR
  have hr := H A R (by linarith) hR le_rfl
  rw [intervalIntegral.integral_add_adjacent_intervals hl hm,
    intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr]

#print axioms integral_split_edges
end JFareyEdge




set_option maxHeartbeats 1500000

open Finset MeasureTheory Set

namespace JDivisorEdge

noncomputable def w (n : ℕ) : ℝ := (n:ℝ) ^ (-17/16:ℝ)
noncomputable def v (n : ℕ) : ℝ := (n.divisors.card : ℝ) * w n

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity
private theorem v_nonneg (n : ℕ) : 0 ≤ v n := mul_nonneg (Nat.cast_nonneg _) (w_nonneg _)


open scoped Interval
theorem w_partial (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range N, w (i+1)) ≤ 17 := by
  let f (x : ℝ) := x^(-17/16:ℝ)
  let a := N-1
  have hn : N = a+1 := by dsimp [a]; omega
  have H := AntitoneOn.sum_le_integral (x₀:=(1:ℝ)) (a:=a)
    ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-17/16:ℝ) ≤ 0)).mono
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
  have hp : 0 ≤ (N:ℝ)^(-1/16:ℝ) := by positivity
  linarith

theorem w_sum : Summable w ∧ (∑' n, w n) ≤ 17 := by
  have hp (N : ℕ) : (∑ i ∈ Finset.range N, w i) ≤ 17 := by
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

theorem tau_partial (N : ℕ) : (∑ n ∈ Finset.range N, v n) ≤ 289 := by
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
  have hw : (∑ i ∈ R, w i) ≤ 17 :=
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
    (∑ i ∈ Finset.range N, v (i+1)) ≤ 289 := by
  have H := tau_partial (N+1)
  rw [Finset.sum_range_succ'] at H
  simpa only [show v 0 = 0 by norm_num [v, w, Real.zero_rpow], add_zero] using H

#print axioms upper
end JDivisorEdge

open Filter
namespace OMA.S_oeis_a000521
private noncomputable def edgeC (n : ℕ) : ℝ :=
  16*(n:ℝ)*Real.exp (2*Real.pi*(n:ℝ)) * (∑' m : ℕ, ‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m)
noncomputable def regularEdgeTotal (left : Bool) (N n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, let : NeZero (i+1) := ⟨by omega⟩
    regularEdgeAt left N (i+1) n

theorem regularEdgeTotal_bound (left : Bool) (N n : ℕ) (hN : 0 < N) (hn : 0 < n) :
    ‖regularEdgeTotal left N n‖ ≤ 289 * edgeC n * (N:ℝ)^(-1/16:ℝ) := by
  have hN' : (0:ℝ) < N := by positivity
  have hC : 0 ≤ edgeC n := by unfold edgeC; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) : let : NeZero (i+1) := ⟨by omega⟩
      ‖regularEdgeAt left N (i+1) n‖ ≤
        (edgeC n / (N:ℝ) * (N:ℝ)^(15/16:ℝ)) * JDivisorEdge.v (i+1) := by
    let k := i+1
    let : NeZero k := ⟨by omega⟩
    have hkN : k ≤ N := by have := Finset.mem_range.mp hi; omega
    refine (?_ : ‖regularEdgeAt left N k n‖ ≤ edgeC n / (N:ℝ) *
      ((k.divisors.card:ℝ) * (k:ℝ)^(-1/8:ℝ))).trans ?_
    · refine (regularEdgeAt_bound left (k:=k) hkN hn).trans_eq ?_
      unfold edgeC
      ring
    · have hk : (0:ℝ) < k := by positivity
      have hpow : (k:ℝ)^(-1/8:ℝ) = (k:ℝ)^(15/16:ℝ)*(k:ℝ)^(-17/16:ℝ) := by
        rw [← Real.rpow_add hk]
        congr 1; norm_num
      rw [hpow]
      unfold JDivisorEdge.v JDivisorEdge.w
      have hkn : (k:ℝ)^(15/16:ℝ) ≤ (N:ℝ)^(15/16:ℝ) :=
        Real.rpow_le_rpow hk.le (by exact_mod_cast hkN) (by norm_num)
      calc
        _ = (edgeC n / (N:ℝ) * (k:ℝ)^(15/16:ℝ)) *
            ((k.divisors.card:ℝ)*(k:ℝ)^(-17/16:ℝ)) := by ring
        _ ≤ _ := by gcongr
  unfold regularEdgeTotal
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (JDivisorEdge.upper N) (by positivity)).trans_eq ?_
  have hpow : (N:ℝ)^(15/16:ℝ) / (N:ℝ) = (N:ℝ)^(-1/16:ℝ) := by
    rw [← Real.rpow_sub_one hN'.ne']
    congr 1; norm_num
  rw [← hpow]
  ring


theorem regularEdgeTotal_tendsto_zero (left : Bool) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => regularEdgeTotal left N n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  have H := h.const_mul (289*edgeC n)
  simp only [mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (1:ℕ)).mono fun N hN => by
      simpa only [Function.comp_apply, neg_div] using regularEdgeTotal_bound left N n (by omega) hn)

noncomputable def regularRestTotal (N n : ℕ) : ℂ :=
  regularEdgeTotal true N n + regularCommonCore N n + regularEdgeTotal false N n

theorem regularRestTotal_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => regularRestTotal N n) atTop (nhds 0) := by
  simpa only [zero_add, regularRestTotal] using
    (((regularEdgeTotal_tendsto_zero true n hn).add (regularCommonCore_tendsto_zero n hn)).add
      (regularEdgeTotal_tendsto_zero false n hn))

#print axioms regularEdgeTotal_bound
#print axioms regularRestTotal_tendsto_zero
end OMA.S_oeis_a000521


open scoped Interval
open Set MeasureTheory Filter
namespace OMA.S_oeis_a000521

private theorem coreKernel_continuous (N k n m : ℕ) (hk : 0 < k) (hN : 0 < N) :
    Continuous (coreKernel N k n m) := by
  have hy : 0 < coreY N := by unfold coreY; positivity
  have hnon (u : ℝ) : ((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 := by
    intro he
    have H := congrArg Complex.im he
    simp [Complex.mul_im] at H
    exact hy.ne' H
  unfold coreKernel
  dsimp only
  have hh (u : ℝ) : ((k:ℂ)^2)*((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) (hnon u)
  fun_prop (disch := assumption)

private noncomputable def regularCoreModeAt (N k n m : ℕ) [NeZero k] : ℂ :=
  JKloosterman.kloosterman (m:ZMod k) (n:ZMod k) *
    (∫ u in -(coreWidth N k)..coreWidth N k, coreKernel N k n m u)

private theorem absCoeff_coreMode_summable {N k : ℕ} [NeZero k] (hkN : k ≤ N) (n m₀ : ℕ)
    (hn : 0 < n) :
    Summable (fun m => (a (m+m₀):ℂ)*regularCoreModeAt N k n (m+m₀)) := by
  have hw : 0 ≤ coreWidth N k := by unfold coreWidth; positivity
  let C := (2*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)) *
    (Real.exp (2*Real.pi*(n:ℝ))*(2*coreWidth N k))
  have hs := ((summable_nat_add_iff m₀).2 abs_coeff_exp_summable).mul_left C
  apply Summable.of_norm
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro m
  have HI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=coreKernel N k n (m+m₀)) (a:= -(coreWidth N k)) (b:=coreWidth N k)
    (fun u hu => by
      rw [Set.uIoc_of_le (by linarith)] at hu
      exact coreKernel_norm (NeZero.pos k) hkN u (abs_le.mpr ⟨hu.1.le,hu.2⟩))
  rw [abs_of_nonneg (by linarith : 0 ≤ coreWidth N k - -(coreWidth N k))] at HI
  simp only [regularCoreModeAt, norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (JKloosterman.kloosterman_nat_bound k _ n hn) HI
    (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
  unfold C
  ring

private theorem coeff_edgeMode_summable {N k : ℕ} [NeZero k] (hkN : k ≤ N) {n : ℕ}
    (hn : 0 < n) (left : Bool) :
    Summable (fun m : ℕ => (a m:ℂ)*regularEdgeModeAt left N k n m) := by
  let C := (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ) * Real.exp (2*Real.pi*(n:ℝ))
  apply Summable.of_norm
  refine (abs_coeff_exp_summable.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro m
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (regularEdgeModeAt_bound left hkN hn m) (norm_nonneg _)).trans_eq ?_
  unfold C
  ring

theorem regularAt_split_eq_farey_modes {N k n : ℕ} [NeZero k] (hkN : k ≤ N) (hn : 0 < n)
    (h h' dL dR : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1)
    (hL : ∀ u, (N:ℤ)+1-k ≤ dL u ∧ dL u ≤ (N:ℤ))
    (hR : ∀ u, (N:ℤ)+1-k ≤ dR u ∧ dR u ≤ (N:ℤ))
    (hrL : ∀ u, (dL u:ZMod k) = -(h' u:ZMod k))
    (hrR : ∀ u, (dR u:ZMod k) = (h' u:ZMod k)) :
    regularEdgeAt true N k n + regularCommonCoreAt N k n + regularEdgeAt false N k n =
      ∑' m : ℕ, (a m:ℂ) * (∑ u : (ZMod k)ˣ,
        ∫ v in -(JFareyEdge.edgeWidth k (dL u)).. JFareyEdge.edgeWidth k (dR u),
          regularPhase (h u) (k:ℤ) (h' u) m n * coreKernel N k n m v) := by
  have hE : JFareyEdge.edgeWidth k (N:ℤ) = coreWidth N k := by
    unfold JFareyEdge.edgeWidth coreWidth
    push_cast
    rfl
  have hf (m : ℕ) :
      regularEdgeModeAt true N k n m + regularCoreModeAt N k n m + regularEdgeModeAt false N k n m =
        ∑ u : (ZMod k)ˣ, ∫ v in -(JFareyEdge.edgeWidth k (dL u)).. JFareyEdge.edgeWidth k (dR u),
          regularPhase (h u) (k:ℤ) (h' u) m n * coreKernel N k n m v := by
    rw [regularEdgeModeAt_eq_farey true n m h h' dL hh hh' hL hrL,
      regularEdgeModeAt_eq_farey false n m h h' dR hh hh' hR hrR]
    unfold regularCoreModeAt
    rw [← regular_core_integral m n h h' hh hh', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hl := (JFareyEdge.edgeWidth_mem hkN (-(h' u:ZMod k))).1
    have hr := (JFareyEdge.edgeWidth_mem hkN (h' u:ZMod k)).1
    rw [JFareyEdge.denLift_unique (N:ℤ) _ (dL u) (hL u) (hrL u), hE] at hl
    rw [JFareyEdge.denLift_unique (N:ℤ) _ (dR u) (hR u) (hrR u), hE] at hr
    have hw : 0 ≤ coreWidth N k := by unfold coreWidth; positivity
    have hi := ((coreKernel_continuous N k n m (NeZero.pos k)
      ((NeZero.pos k).trans_le hkN)).const_mul (regularPhase (h u) (k:ℤ) (h' u) m n)).intervalIntegrable (μ:=volume)
    simpa only [hE, Bool.false_eq_true, if_false, if_true] using (JFareyEdge.integral_split_edges _ hl hw hr (hi _ _)).symm
  have hcore : Summable (fun m : ℕ => (a m:ℂ)*regularCoreModeAt N k n m) := by
    simpa only [Nat.add_zero] using absCoeff_coreMode_summable hkN n 0 hn
  change (∑' m, _) + (∑' m : ℕ, (a m:ℂ)*regularCoreModeAt N k n m) + (∑' m, _) = _
  rw [← (coeff_edgeMode_summable hkN hn true).tsum_add hcore,
    ← ((coeff_edgeMode_summable hkN hn true).add hcore).tsum_add (coeff_edgeMode_summable hkN hn false)]
  congr 1
  funext m
  change (a m:ℂ)*regularEdgeModeAt true N k n m +
      (a m:ℂ)*regularCoreModeAt N k n m +
      (a m:ℂ)*regularEdgeModeAt false N k n m = _
  rw [← mul_add, ← mul_add, hf]

#print axioms regularAt_split_eq_farey_modes
end OMA.S_oeis_a000521


open scoped Interval
open Filter
namespace OMA.S_oeis_a000521

private def fareyNum {k : ℕ} (u : (ZMod k)ˣ) : ℤ := u.val.val
private def fareyInvNum {k : ℕ} (u : (ZMod k)ˣ) : ℤ :=
  -(((u⁻¹ : (ZMod k)ˣ).val.val : ℕ):ℤ)

noncomputable def regularUnsplitAt (N k n : ℕ) [NeZero k] : ℂ :=
  ∑' m : ℕ, (a m:ℂ) * (∑ u : (ZMod k)ˣ,
    ∫ v in -(JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (-(fareyInvNum u:ZMod k))))..
      JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (fareyInvNum u:ZMod k)),
      regularPhase (fareyNum u) (k:ℤ) (fareyInvNum u) m n * coreKernel N k n m v)

theorem regularUnsplitAt_eq (N k n : ℕ) [NeZero k] (hkN : k ≤ N) (hn : 0 < n) :
    regularEdgeAt true N k n + regularCommonCoreAt N k n + regularEdgeAt false N k n =
      regularUnsplitAt N k n := by
  unfold regularUnsplitAt
  refine regularAt_split_eq_farey_modes hkN hn fareyNum fareyInvNum _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u
    simp [fareyNum]
  · intro u
    simp [fareyInvNum, neg_mul, Units.inv_mul]
  · intro u
    exact JFareyEdge.denLift_mem _ _
  · intro u
    exact JFareyEdge.denLift_mem _ _
  · intro u
    exact JFareyEdge.denLift_cast _ _
  · intro u
    exact JFareyEdge.denLift_cast _ _

noncomputable def regularUnsplitTotal (N n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, let : NeZero (i+1) := ⟨by omega⟩
    regularUnsplitAt N (i+1) n

theorem regularRestTotal_eq_unsplit (N n : ℕ) (hn : 0 < n) :
    regularRestTotal N n = regularUnsplitTotal N n := by
  unfold regularRestTotal regularEdgeTotal regularCommonCore regularUnsplitTotal
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let : NeZero (i+1) := ⟨by omega⟩
  exact regularUnsplitAt_eq _ _ _ (Finset.mem_range.mp hi) hn

theorem regularUnsplitTotal_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => regularUnsplitTotal N n) atTop (nhds 0) := by
  simpa only [← regularRestTotal_eq_unsplit _ _ hn] using regularRestTotal_tendsto_zero n hn

#print axioms regularRestTotal_eq_unsplit
#print axioms regularUnsplitTotal_tendsto_zero
end OMA.S_oeis_a000521


open scoped Interval
open Set MeasureTheory Filter
namespace OMA.S_oeis_a000521

private noncomputable def poleKernel (N k n : ℕ) (u : ℝ) : ℂ :=
  let w : ℂ := (u:ℂ)+(coreY N:ℂ)*Complex.I
  Complex.exp ((2*(Real.pi:ℂ)*Complex.I)/((k:ℂ)^2*w) -
    2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)

private theorem poleKernel_continuous (N k n : ℕ) (hk : 0 < k) (hN : 0 < N) :
    Continuous (poleKernel N k n) := by
  have hy : 0 < coreY N := by unfold coreY; positivity
  have hnon (u : ℝ) : ((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 := by
    intro he
    have H := congrArg Complex.im he
    simp [Complex.mul_im] at H
    exact hy.ne' H
  unfold poleKernel
  dsimp only
  have hh (u : ℝ) : ((k:ℂ)^2)*((u:ℂ)+(coreY N:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) (hnon u)
  fun_prop (disch := assumption)


private noncomputable def poleOuterWidth (N k : ℕ) : ℝ := 1/((k:ℝ)*(N:ℝ))
private noncomputable def poleM (n : ℕ) : ℝ := Real.exp (8*Real.pi+2*Real.pi*(n:ℝ))

private theorem poleKernel_edge_norm {N k n : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (u : ℝ) (hu : coreWidth N k ≤ |u|) : ‖poleKernel N k n u‖ ≤ poleM n := by
  let K := (k:ℝ)
  let L := (N:ℝ)
  let y := coreY N
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hKL : K ≤ L := by dsimp [K,L]; exact_mod_cast hkN
  have hL1 : 1 ≤ L := by dsimp [L]; exact_mod_cast hk.trans_le hkN
  have hy : 0 < y := by unfold y coreY; positivity
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have ha : 1/(2*K*L) ≤ |u| := by
    refine le_trans (b := coreWidth N k) ?_ hu
    apply one_div_le_one_div_of_le (by positivity)
    change K*(K+L) ≤ 2*K*L
    nlinarith only [mul_le_mul_of_nonneg_left hKL hK.le]
  have hb : (2*L)⁻¹ ≤ |K*u| := by
    rw [abs_mul, abs_of_pos hK]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hK.le)
    apply le_of_eq
    field_simp
  have hs := pow_le_pow_left₀ (show 0 ≤ (2*L)⁻¹ by positivity) hb 2
  rw [sq_abs] at hs
  have heq : ((2*L)⁻¹)^2 = y/4 := by unfold y coreY L; field_simp; norm_num
  rw [heq] at hs
  let w : ℂ := (u:ℂ)+(y:ℂ)*Complex.I
  have hwre : w.re = u := by simp [w, Complex.mul_re]
  have hwim : w.im = y := by simp [w, Complex.mul_im]
  have hk2 : ((K:ℂ)^2) = ((K^2:ℝ):ℂ) := by push_cast; rfl
  change ‖Complex.exp ((2*(Real.pi:ℂ)*Complex.I)/((K:ℂ)^2*w) -
    2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*w)‖ ≤ _
  rw [Complex.norm_exp, poleM]
  apply Real.exp_le_exp.mpr
  rw [hk2, Complex.sub_re, Complex.div_re, Complex.mul_re (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)) w]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, Complex.I_re, Complex.I_im, hwre, hwim, mul_zero, zero_mul,
    sub_zero, zero_sub, add_zero, zero_add, Complex.normSq_apply]
  norm_num [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  let D := (K^2*u)*(K^2*u)+(K^2*y)*(K^2*y)
  have hD : 0 < D := by
    have H : 0 < K^2*y := by positivity
    unfold D
    nlinarith only [sq_nonneg (K^2*u), mul_pos H H]
  have hg : K^2*y ≤ 4*D := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg K), sq_nonneg (K^2*y)]
  have he : (2*Real.pi*(K^2*y))/D ≤ 8*Real.pi := by
    apply (div_le_iff₀ hD).2
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*Real.pi by positivity)]
  have hn := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ 2*Real.pi*(n:ℝ) by positivity)
  change 2*Real.pi*(K^2*y)/D + 2*Real.pi*(n:ℝ)*y ≤ _
  linarith only [he, hn]

#print axioms poleKernel_edge_norm
end OMA.S_oeis_a000521

open scoped Interval
open Set MeasureTheory
namespace OMA.S_oeis_a000521

private noncomputable def poleWeight {k : ℕ} [NeZero k] (n : ℕ) (u : (ZMod k)ˣ) : ℂ :=
  ZMod.stdAddChar (-u.val+(n:ZMod k)*(u⁻¹).val)

private noncomputable def poleSide (left : Bool) (N k n : ℕ) [NeZero k] : ℂ :=
  ∑ x : (ZMod k)ˣ, ∫ u in coreWidth N k..
    JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (JFareyEdge.edgeSide left x.val)),
    poleWeight n x * poleKernel N k n (if left then -u else u)

private theorem poleSide_bound (left : Bool) {N k n : ℕ} [NeZero k]
    (hkN : k ≤ N) (hn : 0 < n) :
    ‖poleSide left N k n‖ ≤
      (16*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ)*poleM n := by
  let m := (-1 : ZMod k).val
  have hm : (m:ZMod k) = -1 := ZMod.natCast_zmod_val _
  have hK := NeZero.pos k
  have hc : Continuous (fun u : ℝ => poleKernel N k n (if left then -u else u)) := by
    have H := poleKernel_continuous N k n hK (hK.trans_le hkN)
    cases left
    · exact H
    · exact H.comp continuous_neg
  have hab := (JFareyEdge.edgeWidth_mem hkN (0 : ZMod k)).1.trans (JFareyEdge.edgeWidth_mem hkN (0 : ZMod k)).2
  have EE : JFareyEdge.edgeWidth k (N:ℤ) = coreWidth N k := by unfold JFareyEdge.edgeWidth coreWidth; push_cast; rfl
  have H := JFareyEdge.edge_mode_bound hkN left m n hn _ (poleM n) (by unfold poleM; positivity)
    (hc.continuousOn.intervalIntegrable_of_Icc hab) (fun u hu => by
      have hw : 0 ≤ coreWidth N k := by unfold coreWidth; positivity
      have hu0 : 0 ≤ u := hw.trans (EE ▸ hu.1)
      apply poleKernel_edge_norm hK hkN
      rw [show |(if left then -u else u)| = u by cases left <;> simp [abs_of_nonneg hu0] ]
      exact EE ▸ hu.1)
  simpa only [hm, neg_one_mul, EE, poleSide, poleWeight] using H

private noncomputable def poleAt (N k n : ℕ) [NeZero k] : ℂ :=
  ∑ x : (ZMod k)ˣ,
    ∫ u in -(JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (-x.val)))..
      JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) x.val),
      poleWeight n x * poleKernel N k n u

private noncomputable def poleCoreAt (N k n : ℕ) [NeZero k] : ℂ :=
  JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k) *
    (∫ u in -(coreWidth N k)..coreWidth N k, poleKernel N k n u)

noncomputable def poleAlignedAt (N k n : ℕ) [NeZero k] : ℂ :=
  JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k) *
    (∫ u in -(poleOuterWidth N k)..poleOuterWidth N k, poleKernel N k n u)

private theorem poleAt_split {N k n : ℕ} [NeZero k] (hkN : k ≤ N) :
    poleAt N k n = poleSide true N k n + poleCoreAt N k n + poleSide false N k n := by
  classical
  have EE : JFareyEdge.edgeWidth k (N:ℤ) = coreWidth N k := by unfold JFareyEdge.edgeWidth coreWidth; push_cast; rfl
  have hsum : (∑ x : (ZMod k)ˣ, poleWeight n x) = JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k) := by
    simp [JKloosterman.kloosterman, poleWeight]
  have hc := poleKernel_continuous N k n (NeZero.pos k) ((NeZero.pos k).trans_le hkN)
  unfold poleAt poleSide poleCoreAt
  rw [← hsum, Finset.sum_mul]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hl := (JFareyEdge.edgeWidth_mem hkN (-x.val)).1
  have hr := (JFareyEdge.edgeWidth_mem hkN x.val).1
  rw [EE] at hl hr
  have h := JFareyEdge.integral_split_edges (fun u => poleWeight n x*poleKernel N k n u)
    hl (by unfold coreWidth; positivity) hr ((hc.const_mul (poleWeight n x)).intervalIntegrable _ _)
  rw [h]
  rw [JFareyEdge.edge_left_reflect]
  rfl

private theorem poleCoreAt_outer_bound {N k n : ℕ} [NeZero k]
    (hkN : k ≤ N) (hn : 0 < n) :
    ‖poleCoreAt N k n-poleAlignedAt N k n‖ ≤
      (4*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ)*poleM n := by
  let A := coreWidth N k
  let B := poleOuterWidth N k
  let S := JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k)
  let F := poleKernel N k n
  have hA : 0 ≤ A := by unfold A coreWidth; positivity
  have hK := NeZero.pos k
  have hN := hK.trans_le hkN
  have hk : (0:ℝ) < k := by exact_mod_cast hK
  have hAB : A ≤ B := by
    unfold A B coreWidth poleOuterWidth
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ hk.le
    linarith
  have hcont : Continuous F := poleKernel_continuous N k n hK hN
  have he := JFareyEdge.integral_split_edges F hAB hA hAB (hcont.intervalIntegrable _ _)
  have HI : ‖∫ u in A..B, F u‖ ≤ poleM n * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=poleM n) (fun u hu => ?_)).trans ?_
    · rw [Set.uIoc_of_le hAB] at hu
      exact poleKernel_edge_norm hK hkN u (hu.1.le.trans (le_abs_self _))
    · rw [abs_of_nonneg (sub_nonneg.mpr hAB)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold poleM; positivity)
  have HJ : ‖∫ u in -B.. -A, F u‖ ≤ poleM n * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=poleM n) (fun u hu => ?_)).trans ?_
    · rw [Set.uIoc_of_le (by linarith : -B ≤ -A)] at hu
      apply poleKernel_edge_norm hK hkN
      linarith [neg_le_abs u, hu.2]
    · rw [abs_of_nonneg (by linarith : 0 ≤ -A - -B)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold poleM; positivity)
  have he' : (∫ u in -A..A, F u) - (∫ u in -B..B, F u) =
      -((∫ u in -B.. -A, F u) + (∫ u in A..B, F u)) := by rw [he]; ring
  change ‖S*(∫ u in -A..A, F u) - S*(∫ u in -B..B, F u)‖ ≤ _
  rw [← mul_sub, he', norm_mul, norm_neg]
  have hS : ‖S‖ ≤ 2*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
    simpa only [S, ZMod.natCast_zmod_val] using JKloosterman.kloosterman_nat_bound k (-1:ZMod k).val n hn
  refine (mul_le_mul hS ((norm_add_le _ _).trans (add_le_add HJ HI))
    (norm_nonneg _) (by positivity)).trans ?_
  have hpow : (k:ℝ)^(3/4:ℝ)/(k:ℝ) = (k:ℝ)^(-1/4:ℝ) := by
    rw [← Real.rpow_sub_one hk.ne']; congr 1; norm_num
  have hp : (k:ℝ)^(-1/4:ℝ) ≤ (k:ℝ)^(-1/8:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (by norm_num)
  calc
    _ = (4*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/4:ℝ))/(N:ℝ)*poleM n := by
      unfold B poleOuterWidth
      rw [← hpow]
      ring
    _ ≤ _ := by gcongr; unfold poleM; positivity

theorem poleAlignmentAt_bound {N k n : ℕ} [NeZero k] (hkN : k ≤ N) (hn : 0 < n) :
    ‖poleAt N k n-poleAlignedAt N k n‖ ≤
      (36*(n:ℝ)*(k.divisors.card:ℝ)*(k:ℝ)^(-1/8:ℝ))/(N:ℝ)*poleM n := by
  rw [poleAt_split hkN]
  rw [show poleSide true N k n + poleCoreAt N k n + poleSide false N k n - poleAlignedAt N k n =
    (poleSide true N k n + (poleCoreAt N k n - poleAlignedAt N k n)) + poleSide false N k n by ring]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (poleSide_bound true hkN hn) (poleCoreAt_outer_bound hkN hn)))
    (poleSide_bound false hkN hn))).trans_eq ?_
  ring

#print axioms poleAt_split
#print axioms poleAlignmentAt_bound
end OMA.S_oeis_a000521

open scoped Interval
open Filter
namespace OMA.S_oeis_a000521
private noncomputable def poleC (n : ℕ) : ℝ := 36*(n:ℝ)*poleM n

noncomputable def poleDifference (N n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, let : NeZero (i+1) := ⟨by omega⟩
    poleAt N (i+1) n-poleAlignedAt N (i+1) n
theorem poleDifference_bound (N n : ℕ) (hN : 0 < N) (hn : 0 < n) :
    ‖poleDifference N n‖ ≤ 289 * poleC n * (N:ℝ)^(-1/16:ℝ) := by
  have hN' : (0:ℝ) < N := by positivity
  have hC : 0 ≤ poleC n := by unfold poleC poleM; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) : let : NeZero (i+1) := ⟨by omega⟩
      ‖poleAt N (i+1) n-poleAlignedAt N (i+1) n‖ ≤
        (poleC n / (N:ℝ) * (N:ℝ)^(15/16:ℝ)) * JDivisorEdge.v (i+1) := by
    let k := i+1
    let : NeZero k := ⟨by omega⟩
    have hkN : k ≤ N := by have := Finset.mem_range.mp hi; omega
    refine (?_ : ‖poleAt N k n-poleAlignedAt N k n‖ ≤ poleC n / (N:ℝ) *
      ((k.divisors.card:ℝ) * (k:ℝ)^(-1/8:ℝ))).trans ?_
    · refine (poleAlignmentAt_bound (k:=k) hkN hn).trans_eq ?_
      unfold poleC
      ring
    · have hk : (0:ℝ) < k := by positivity
      have hpow : (k:ℝ)^(-1/8:ℝ) = (k:ℝ)^(15/16:ℝ)*(k:ℝ)^(-17/16:ℝ) := by
        rw [← Real.rpow_add hk]
        congr 1; norm_num
      rw [hpow]
      unfold JDivisorEdge.v JDivisorEdge.w
      have hkn : (k:ℝ)^(15/16:ℝ) ≤ (N:ℝ)^(15/16:ℝ) :=
        Real.rpow_le_rpow hk.le (by exact_mod_cast hkN) (by norm_num)
      calc
        _ = (poleC n / (N:ℝ) * (k:ℝ)^(15/16:ℝ)) *
            ((k.divisors.card:ℝ)*(k:ℝ)^(-17/16:ℝ)) := by ring
        _ ≤ _ := by gcongr
  unfold poleDifference
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (JDivisorEdge.upper N) (by positivity)).trans_eq ?_
  have hpow : (N:ℝ)^(15/16:ℝ) / (N:ℝ) = (N:ℝ)^(-1/16:ℝ) := by
    rw [← Real.rpow_sub_one hN'.ne']
    congr 1; norm_num
  rw [← hpow]
  ring


theorem poleDifference_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => poleDifference N n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  have H := h.const_mul (289*poleC n)
  simp only [mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (1:ℕ)).mono fun N hN => by
      simpa only [Function.comp_apply, neg_div] using poleDifference_bound N n (by omega) hn)


theorem poleAt_eq_farey {N k : ℕ} [NeZero k] (n : ℕ)
    (h h' dL dR : (ZMod k)ˣ → ℤ)
    (hh : ∀ u, (h u:ZMod k)=u.val)
    (hh' : ∀ u, (h' u:ZMod k)*u.val = -1)
    (hL : ∀ u, (N:ℤ)+1-k ≤ dL u ∧ dL u ≤ (N:ℤ))
    (hR : ∀ u, (N:ℤ)+1-k ≤ dR u ∧ dR u ≤ (N:ℤ))
    (hrL : ∀ u, (dL u:ZMod k) = -(h' u:ZMod k))
    (hrR : ∀ u, (dR u:ZMod k) = (h' u:ZMod k)) :
    poleAt N k n =
      ∑ u : (ZMod k)ˣ, ∫ v in -(JFareyEdge.edgeWidth k (dL u)).. JFareyEdge.edgeWidth k (dR u),
        fareyPhase (h u) (k:ℤ) (h' u) n * poleKernel N k n v := by
  classical
  unfold poleAt
  refine ((phaseReindex k).sum_comp _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro u _
  have H := congrArg (fun z : ZMod k => -z) (neg_lift_eq_inv u (h' u) (hh' u))
  rw [neg_neg, ← phaseReindex_val] at H
  have heL := JFareyEdge.denLift_unique (N:ℤ) (-(phaseReindex k u).val)
    (dL u) (hL u) (by rw [← H]; exact hrL u)
  have heR := JFareyEdge.denLift_unique (N:ℤ) (phaseReindex k u).val
    (dR u) (hR u) (by rw [← H]; exact hrR u)
  rw [heL, heR, poleWeight, ← fareyPhase_eq_character n u (h u) (h' u) (hh u) (hh' u)]

#print axioms poleDifference_bound
#print axioms poleDifference_tendsto_zero
#print axioms poleAt_eq_farey
end OMA.S_oeis_a000521






namespace OMA.S_oeis_a000521

/-- The gap to a mediant on each side, assuming cross determinant one. -/
theorem mediant_gaps {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hdet : c*b-a*d=1) :
    (a+c)/(b+d)-a/b = 1/(b*(b+d)) ∧
    c/d-(a+c)/(b+d) = 1/(d*(b+d)) := by
  have hs : b+d ≠ 0 := (add_pos hb hd).ne'
  constructor
  · field_simp
    linear_combination hdet
  · field_simp
    linear_combination hdet

/-- Both gaps are between the bounds used at order N. -/
theorem farey_mediant_bounds {a b c d N : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hbN : b ≤ N) (hdN : d ≤ N)
    (hs : N+1 ≤ b+d) (hdet : c*b-a*d=1) :
    (1/(b*(b+N)) ≤ (a+c)/(b+d)-a/b ∧
      (a+c)/(b+d)-a/b ≤ 1/(b*(N+1))) ∧
    (1/(d*(d+N)) ≤ c/d-(a+c)/(b+d) ∧
      c/d-(a+c)/(b+d) ≤ 1/(d*(N+1))) := by
  obtain ⟨hl,hr⟩ := mediant_gaps hb hd hdet
  have hN : 0 < N := hb.trans_le hbN
  rw [hl,hr]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith : b+d ≤ b+N) hb.le)
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hs hb.le)
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith : b+d ≤ d+N) hd.le)
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hs hd.le)

/-- Every fraction strictly between determinant-one neighbors has denominator at least b+d. -/
theorem intermediate_den_ge {a b c d p q : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hdet : c*b-a*d=1)
    (hleft : a*q < p*b) (hright : p*d < c*q) :
    b+d ≤ q := by
  have hl : 1 ≤ p*b-a*q := by omega
  have hr : 1 ≤ c*q-p*d := by omega
  have h1 := mul_le_mul_of_nonneg_left hr hb.le
  have h2 := mul_le_mul_of_nonneg_left hl hd.le
  have hq : b*(c*q-p*d)+d*(p*b-a*q)=q := by
    linear_combination q*hdet
  linarith

theorem farey_transformed_height {k N u : ℝ} (hk : 0 < k) (hkN : k ≤ N)
    (hu : |u| ≤ 1/(k*N)) :
    (1/2:ℝ) ≤ (1/N^2)/(k^2*(u^2+(1/N^2)^2)) := by
  have hN : 0 < N := hk.trans_le hkN
  have hu' : k*|u| ≤ 1/N := by
    calc
      k*|u| ≤ k*(1/(k*N)) := mul_le_mul_of_nonneg_left hu hk.le
      _ = 1/N := by field_simp
  have hku : (k*u)^2 ≤ (1/N)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ k*|u|) hu' 2
    simpa only [mul_pow, sq_abs] using hh
  have hk' : k*(1/N^2) ≤ 1/N := by
    calc
      k*(1/N^2) ≤ N*(1/N^2) := mul_le_mul_of_nonneg_right hkN (by positivity)
      _ = 1/N := by field_simp
  have hkv := pow_le_pow_left₀ (by positivity : 0 ≤ k*(1/N^2)) hk' 2
  have hs : (1/N)^2 = 1/N^2 := by ring
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hku, hkv, hs]

#print axioms mediant_gaps
#print axioms farey_mediant_bounds
#print axioms intermediate_den_ge
#print axioms farey_transformed_height
end OMA.S_oeis_a000521


namespace OMA.S_oeis_a000521

/-- Construct the right neighbor by choosing the largest available
denominator in the determinant-one residue class. -/
theorem farey_successor_of_bezout {p q N s t : ℤ}
    (hp : 0 ≤ p) (hpq : p < q) (hqN : q ≤ N)
    (hbez : s*p+1=q*t) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ N ∧ q+b ≥ N+1 ∧ 0 < a ∧ a ≤ b ∧
      a*q-p*b=1 ∧ IsCoprime a b ∧
      (∀ r d : ℤ, d ≤ N → ¬ (p*d < r*q ∧ r*b < a*d)) := by
  have hq : 0 < q := hp.trans_lt hpq
  let w := (N-s) % q
  let j := (N-s) / q
  let b := N-w
  let a := t+p*j
  have hw0 : 0 ≤ w := Int.emod_nonneg _ hq.ne'
  have hwq : w < q := Int.emod_lt_of_pos _ hq
  have he : w+q*j=N-s := Int.emod_add_mul_ediv _ _
  have hb : 0 < b := by dsimp [b]; omega
  have hbN : b ≤ N := by dsimp [b]; omega
  have hqb : q+b ≥ N+1 := by dsimp [b]; omega
  have hdet : a*q-p*b=1 := by
    dsimp [a,b]
    linear_combination p*he - hbez
  have ha : 0 < a := by
    by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg hn hq.le
    have ht := mul_nonneg hp hb.le
    linarith
  have hab : a ≤ b := by
    have hd : 1 ≤ q-p := by omega
    have hb1 : 1 ≤ b := by omega
    have hprod : 1 ≤ (q-p)*b := by
      simpa only [one_mul] using mul_le_mul hd hb1 (by decide : (0:ℤ) ≤ 1) (by omega)
    by_contra! hab
    have hz : 0 < (a-b)*q := mul_pos (sub_pos.mpr hab) hq
    nlinarith
  refine ⟨a,b,hb,hbN,hqb,ha,hab,hdet,⟨q,-p,by linarith⟩,?_⟩
  intro r d hd ⟨hl,hr⟩
  have := intermediate_den_ge hq hb hdet hl hr
  omega

theorem farey_successor (p q N : ℕ) (hpq : p < q) (hqN : q ≤ N) (hc : p.Coprime q) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ (N:ℤ) ∧ (q:ℤ)+b ≥ (N:ℤ)+1 ∧ 0 < a ∧ a ≤ b ∧
      a*(q:ℤ)-(p:ℤ)*b=1 ∧ IsCoprime a b ∧
      (∀ r d : ℤ, d ≤ (N:ℤ) → ¬ ((p:ℤ)*d < r*(q:ℤ) ∧ r*b < a*d)) := by
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one] at hbez
  apply farey_successor_of_bezout (s:= -p.gcdA q) (t:=p.gcdB q)
    (by positivity) (by exact_mod_cast hpq) (by exact_mod_cast hqN)
  linarith

#print axioms farey_successor
end OMA.S_oeis_a000521


namespace OMA.S_oeis_a000521

/-- Among negative fractions with an integer numerator and denominator at most N,
the rightmost is -1/N. -/
theorem farey_wrap_neighbor {a b N : ℤ} (ha : a < 0) (hb : 0 < b) (hbN : b ≤ N) :
    (a:ℝ)/(b:ℝ) ≤ -1/(N:ℝ) := by
  have hb' : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have hN' : (0:ℝ) < (N:ℝ) := by exact_mod_cast hb.trans_le hbN
  have ha' : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
  calc
    (a:ℝ)/(b:ℝ) ≤ -1/(b:ℝ) := div_le_div_of_nonneg_right ha' hb'.le
    _ ≤ -1/(N:ℝ) := by
      simp only [neg_div]
      exact neg_le_neg (one_div_le_one_div_of_le hb' (by exact_mod_cast hbN))

theorem farey_wrap_cut (N : ℝ) :
    ((-1:ℝ)+0)/(N+1) = -1/(N+1) := by rw [add_zero]

#print axioms farey_wrap_neighbor
end OMA.S_oeis_a000521


open scoped BigOperators
namespace OMA.S_oeis_a000521

def fareySet (N : ℕ) : Finset ℚ :=
  (((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun p : ℕ × ℕ => 0 < p.2 ∧ p.1 ≤ p.2 ∧ p.1.Coprime p.2)).image
      (fun p : ℕ × ℕ => (p.1:ℚ)/p.2)

private theorem mem_fareySet {N : ℕ} {r : ℚ} : r ∈ fareySet N ↔
    0 ≤ r.num ∧ r.num ≤ (r.den:ℤ) ∧ r.den ≤ N := by
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h, hb, hab', hc⟩ := Finset.mem_filter.mp hab
    have hbN := (Finset.mem_product.mp h).2
    have hb' : (0:ℤ) < (b:ℤ) := by exact_mod_cast hb
    have hc' : Nat.Coprime ((a:ℤ).natAbs) ((b:ℤ).natAbs) := by simpa using hc
    have hrn := Rat.num_div_eq_of_coprime hb' hc'
    have hrd := Rat.den_div_eq_of_coprime hb' hc'
    have hrd' : ((((a:ℚ)/b).den):ℤ) = (b:ℤ) := by simpa only [Int.cast_natCast] using hrd
    have HN : (((a:ℚ)/b).den) = b := Int.ofNat_inj.mp hrd'
    rw [HN]
    have hn' : ((a:ℚ)/b).num = (a:ℤ) := by simpa using hrn
    rw [hn']
    exact ⟨by positivity, by exact_mod_cast hab', by simpa using hbN⟩
  · rintro ⟨h0,h1,hN⟩
    have ht : (r.num.toNat:ℤ) = r.num := Int.toNat_of_nonneg h0
    have hp : r.num.toNat ≤ r.den := by exact_mod_cast (show (r.num.toNat:ℤ) ≤ r.den by rwa [ht])
    have habs : r.num.toNat = r.num.natAbs :=
      Int.ofNat_inj.mp (ht.trans (Int.natAbs_of_nonneg h0).symm)
    have hc : r.num.toNat.Coprime r.den := habs.symm ▸ r.reduced
    refine Finset.mem_image.mpr ⟨(r.num.toNat,r.den), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, r.den_pos, hp, hc⟩
    · simp only
      exact_mod_cast (show (r.num.toNat:ℚ)/r.den = r by
        rw [← Int.cast_natCast, ht, Rat.num_div_den])

private theorem fareySet_between {N : ℕ} {r : ℚ} (hr : r ∈ fareySet N) : 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨h0,h1,_⟩ := mem_fareySet.mp hr
  rw [← Rat.num_div_den r]
  exact ⟨div_nonneg (by exact_mod_cast h0) (by positivity),
    (div_le_one (by positivity : 0 < (r.den:ℚ))).mpr (by exact_mod_cast h1)⟩

private theorem fareySet_zero {N : ℕ} (hN : 1 ≤ N) : (0:ℚ) ∈ fareySet N := by
  simpa using (mem_fareySet (r:=(0:ℚ)) (N:=N)).mpr ⟨by decide, by decide, by simpa⟩

private theorem fareySet_one {N : ℕ} (hN : 1 ≤ N) : (1:ℚ) ∈ fareySet N := by
  simpa using (mem_fareySet (r:=(1:ℚ)) (N:=N)).mpr ⟨by decide, by decide, by simpa⟩

private theorem rat_lt_iff_cross {x z : ℚ} : x < z ↔ x.num * (z.den:ℤ) < z.num * (x.den:ℤ) := by
  constructor
  · intro h
    rw [← Rat.num_div_den x, ← Rat.num_div_den z, div_lt_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  · intro h
    rw [← Rat.num_div_den x, ← Rat.num_div_den z, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h

theorem fareySet_adjacent {N : ℕ} {x z : ℚ} (hx : x ∈ fareySet N) (hz : z ∈ fareySet N)
    (hlt : x < z) (hgap : ∀ r ∈ fareySet N, ¬ (x < r ∧ r < z)) :
    z.num*(x.den:ℤ)-x.num*(z.den:ℤ)=1 ∧ N+1 ≤ x.den+z.den := by
  obtain ⟨hx0,_,hxN⟩ := mem_fareySet.mp hx
  have hp : x.num.toNat < x.den := by
    have hh := rat_lt_iff_cross.mp (hlt.trans_le (fareySet_between hz).2)
    norm_num at hh
    exact_mod_cast (show (x.num.toNat:ℤ) < x.den by rwa [Int.toNat_of_nonneg hx0])
  have habs : x.num.toNat = x.num.natAbs :=
    Int.ofNat_inj.mp ((Int.toNat_of_nonneg hx0).trans (Int.natAbs_of_nonneg hx0).symm)
  have hc : x.num.toNat.Coprime x.den := habs.symm ▸ x.reduced
  obtain ⟨a,b,hb,hbN,hs,ha,hab,hdet,hcop,hbetween⟩ :=
    farey_successor x.num.toNat x.den N hp hxN hc
  rw [Int.toNat_of_nonneg hx0] at hdet hbetween
  let r : ℚ := (a:ℚ)/(b:ℚ)
  have hc' := Int.isCoprime_iff_nat_coprime.mp hcop
  have hn : r.num = a := Rat.num_div_eq_of_coprime hb hc'
  have hd : (r.den:ℤ) = b := Rat.den_div_eq_of_coprime hb hc'
  have hr : r ∈ fareySet N := mem_fareySet.mpr ⟨by omega, by omega, by omega⟩
  have hxr : x < r := by apply rat_lt_iff_cross.mpr; rw [hn,hd]; omega
  have he : z = r := by
    rcases lt_trichotomy z r with ha | he | ha
    · exfalso
      have h₁ := rat_lt_iff_cross.mp hlt
      have h₂ := rat_lt_iff_cross.mp ha
      rw [hn,hd] at h₂
      exact hbetween z.num z.den (by exact_mod_cast (mem_fareySet.mp hz).2.2) ⟨h₁,h₂⟩
    · exact he
    · exact False.elim (hgap r hr ⟨hxr,ha⟩)
  rw [he, hn, hd]
  exact ⟨hdet, by omega⟩

#print axioms fareySet_adjacent
end OMA.S_oeis_a000521


open scoped Interval BigOperators
namespace OMA.S_oeis_a000521

noncomputable def fareyAt (N i : ℕ) : ℚ :=
  if hi : i < (fareySet N).card then (fareySet N).orderEmbOfFin rfl ⟨i,hi⟩ else 1

private theorem fareyAt_mem {N i : ℕ} (hi : i < (fareySet N).card) :
    fareyAt N i ∈ fareySet N := by
  simp [fareyAt, hi]

theorem fareyAt_adjacent {N i : ℕ} (hi : i+1 < (fareySet N).card) :
    (fareyAt N (i+1)).num*((fareyAt N i).den:ℤ) -
      (fareyAt N i).num*((fareyAt N (i+1)).den:ℤ) = 1 ∧
      N+1 ≤ (fareyAt N i).den+(fareyAt N (i+1)).den := by
  have hi₀ : i < (fareySet N).card := by omega
  let e := (fareySet N).orderEmbOfFin rfl
  have hlt : fareyAt N i < fareyAt N (i+1) := by
    simpa only [fareyAt, dif_pos hi₀, dif_pos hi] using
      e.strictMono (show (⟨i,hi₀⟩ : Fin (fareySet N).card) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
  apply fareySet_adjacent (fareyAt_mem hi₀) (fareyAt_mem hi) hlt
  intro r hr ⟨hl,hu⟩
  have hm : r ∈ Set.range e := by
    rw [show Set.range e = (fareySet N : Set ℚ) from Finset.range_orderEmbOfFin _ _]
    exact hr
  obtain ⟨j,rfl⟩ := hm
  have h1 := e.strictMono.lt_iff_lt.mp
    (show e ⟨i,hi₀⟩ < e j by simpa only [fareyAt, dif_pos hi₀] using hl)
  have h2 := e.strictMono.lt_iff_lt.mp
    (show e j < e ⟨i+1,hi⟩ by simpa only [fareyAt, dif_pos hi] using hu)
  exact (not_lt_of_ge (Nat.succ_le_of_lt h1)) h2

private theorem fareySet_card_ge_two {N : ℕ} (hN : 1 ≤ N) : 2 ≤ (fareySet N).card := by
  have h : ({0,1}:Finset ℚ) ⊆ fareySet N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact fareySet_zero hN
    · exact fareySet_one hN
  simpa using Finset.card_le_card h

private theorem fareyAt_last {N : ℕ} (hN : 1 ≤ N) :
    fareyAt N ((fareySet N).card-1) = 1 := by
  have hc := fareySet_card_ge_two hN
  have hn : (fareySet N).Nonempty := ⟨1, fareySet_one hN⟩
  have hh : (fareySet N).max' hn = 1 := by
    exact le_antisymm (fareySet_between (Finset.max'_mem _ _)).2
      (Finset.le_max' _ _ (fareySet_one hN))
  simpa only [fareyAt, dif_pos (by omega : (fareySet N).card-1 < (fareySet N).card), hh]
    using Finset.orderEmbOfFin_last (s:=fareySet N) rfl (by omega)

noncomputable def fareyCut (N : ℕ) : ℕ → ℝ
  | 0 => -1/((N:ℝ)+1)
  | i+1 =>
    let x := fareyAt N i
    let z := fareyAt N (i+1)
    ((x.num:ℝ)+(z.num:ℝ))/((x.den:ℝ)+(z.den:ℝ))

theorem fareyCut_last {N : ℕ} (hN : 1 ≤ N) :
    fareyCut N ((fareySet N).card-1) = 1 - 1/((N:ℝ)+1) := by
  have hc := fareySet_card_ge_two hN
  let i := (fareySet N).card-2
  have hi : i+1 < (fareySet N).card := by dsimp [i]; omega
  have he : i+1 = (fareySet N).card-1 := by dsimp [i]; omega
  have hl : fareyAt N (i+1) = 1 := by rw [he, fareyAt_last hN]
  have F := fareyAt_adjacent hi
  rw [hl] at F
  norm_num at F
  let x := fareyAt N i
  have hx := (mem_fareySet.mp (fareyAt_mem (N:=N) (i:=i) (by omega))).2.2
  have hd : x.den = N := by dsimp [x]; omega
  have hn : x.num+1 = (N:ℤ) := by dsimp [x]; omega
  rw [← he, fareyCut, hl]
  change ((x.num:ℝ) + ((1:ℚ).num:ℝ))/((x.den:ℝ)+((1:ℚ).den:ℝ)) = _
  rw [hd]
  norm_num
  have hn' : (x.num:ℝ)+1 = (N:ℝ) := by exact_mod_cast hn
  rw [hn']
  field_simp
  ring

/-- Exact decomposition along the consecutive Farey mediant cuts. -/
theorem farey_integral_partition {f : ℝ → ℂ} (hf : Function.Periodic f 1)
    (hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in (0:ℝ)..1, f x) =
    ∑ i ∈ Finset.range ((fareySet N).card-1),
      ∫ x in fareyCut N i..fareyCut N (i+1), f x := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hi _ _),
    fareyCut_last hN, fareyCut]
  simpa only [zero_add, sub_eq_neg_add, neg_div] using
    hf.intervalIntegral_add_eq 0 (-1/((N:ℝ)+1))

#print axioms fareyCut_last
#print axioms farey_integral_partition
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521

theorem fareyCut_adjacent_bounds {N i : ℕ} (hi : i+1 < (fareySet N).card) :
    let x := fareyAt N i
    let z := fareyAt N (i+1)
    (1/((x.den:ℝ)*(x.den+N)) ≤ fareyCut N (i+1)-(x:ℝ) ∧
      fareyCut N (i+1)-(x:ℝ) ≤ 1/((x.den:ℝ)*(N+1))) ∧
    (1/((z.den:ℝ)*(z.den+N)) ≤ (z:ℝ)-fareyCut N (i+1) ∧
      (z:ℝ)-fareyCut N (i+1) ≤ 1/((z.den:ℝ)*(N+1))) := by
  let x := fareyAt N i
  let z := fareyAt N (i+1)
  have hc : fareyCut N (i+1) =
      ((x.num:ℝ)+(z.num:ℝ))/((x.den:ℝ)+(z.den:ℝ)) := rfl
  have hx : (x:ℝ) = (x.num:ℝ)/x.den := by exact_mod_cast (Rat.num_div_den x).symm
  have hz : (z:ℝ) = (z.num:ℝ)/z.den := by exact_mod_cast (Rat.num_div_den z).symm
  have hxN := (mem_fareySet.mp (fareyAt_mem (N:=N) (i:=i) (by omega))).2.2
  have hzN := (mem_fareySet.mp (fareyAt_mem (N:=N) hi)).2.2
  obtain ⟨hl, hr⟩ := fareyAt_adjacent hi
  dsimp only
  change _ ∧ _ 
  rw [hc, hx, hz]
  exact farey_mediant_bounds (by positivity) (by positivity) (by exact_mod_cast hxN)
    (by exact_mod_cast hzN) (by exact_mod_cast hr) (by exact_mod_cast hl)

#print axioms fareyCut_adjacent_bounds
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521

private theorem fareyAt_zero {N : ℕ} (hN : 1 ≤ N) : fareyAt N 0 = 0 := by
  have hc := fareySet_card_ge_two hN
  have hn : (fareySet N).Nonempty := ⟨0, fareySet_zero hN⟩
  have hh : (fareySet N).min' hn = 0 := by
    exact le_antisymm (Finset.min'_le _ _ (fareySet_zero hN))
      (fareySet_between (Finset.min'_mem _ _)).1
  simpa only [fareyAt, dif_pos (by omega : 0 < (fareySet N).card), hh]
    using Finset.orderEmbOfFin_zero (s:=fareySet N) rfl (by omega)

theorem fareyCut_arc_abs {N i : ℕ} (hN : 1 ≤ N) (hi : i < (fareySet N).card-1)
    {x : ℝ} (hl : fareyCut N i ≤ x) (hu : x ≤ fareyCut N (i+1)) :
    |x - (fareyAt N i:ℝ)| ≤ 1/(((fareyAt N i).den:ℝ)*N) := by
  have hi' : i+1 < (fareySet N).card := by omega
  have hr := (fareyCut_adjacent_bounds hi').1.2
  have hleft : (fareyAt N i:ℝ)-fareyCut N i ≤ 1/(((fareyAt N i).den:ℝ)*(N+1)) := by
    cases i with
    | zero => simp [fareyAt_zero hN, fareyCut, neg_div]
    | succ i =>
      exact (fareyCut_adjacent_bounds (N:=N) (i:=i) (by omega)).2.2
  have hc : 1/(((fareyAt N i).den:ℝ)*(N+1)) ≤ 1/(((fareyAt N i).den:ℝ)*N) := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms fareyCut_arc_abs
end OMA.S_oeis_a000521


open scoped Interval BigOperators
open EisensteinSeries
namespace OMA.S_oeis_a000521

noncomputable def aHorizontalIntegrand (n : ℕ) (y x : ℝ) : ℂ :=
  let q := Function.Periodic.qParam 1 ((x:ℂ)+(y:ℂ)*Complex.I)
  qan q / q^(n+1)

private theorem aHorizontalIntegrand_periodic (n : ℕ) (y : ℝ) :
    Function.Periodic (aHorizontalIntegrand n y) 1 := by
  intro x
  have he : Function.Periodic.qParam 1 (((x+1:ℝ):ℂ)+(y:ℂ)*Complex.I) =
      Function.Periodic.qParam 1 ((x:ℂ)+(y:ℂ)*Complex.I) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_add]
    rw [show 2*(Real.pi:ℂ)*Complex.I*((x:ℂ)+1+(y:ℂ)*Complex.I) =
      2*(Real.pi:ℂ)*Complex.I*((x:ℂ)+(y:ℂ)*Complex.I)+2*(Real.pi:ℂ)*Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [aHorizontalIntegrand, he]

private theorem aHorizontalIntegrand_continuous (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Continuous (aHorizontalIntegrand n y) := by
  let q (x : ℝ) := Function.Periodic.qParam 1 ((x:ℂ)+(y:ℂ)*Complex.I)
  have hc : Continuous q := Function.Periodic.continuous_qParam.comp (by fun_prop)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hq : q x ∈ Metric.ball (0:ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using hy)
  have hd : ContinuousAt qan (q x) := qan_diff.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds hq)
  exact (hd.comp hc.continuousAt).div (hc.continuousAt.pow _) (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))

private theorem aHorizontalIntegrand_eq (n : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    aHorizontalIntegrand n y x =
      ((E₄ (horTau y hy x))^3 / ModularForm.discriminant (horTau y hy x)) *
        Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)) := by
  let τ := horTau y hy x
  let q := Function.Periodic.qParam 1 (τ:ℂ)
  have hq : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hx : Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*((x:ℂ)+(y:ℂ)*Complex.I)) =
      (q^n)⁻¹ := by
    have hqe : q = Complex.exp (2*(Real.pi:ℂ)*Complex.I*(τ:ℂ)) := by
      simp [q, Function.Periodic.qParam]
    rw [hqe, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    change -(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ:ℂ) =
      -((n:ℂ)*(2*(Real.pi:ℂ)*Complex.I*(τ:ℂ)))
    ring
  change qan q / q^(n+1) = _
  rw [qan_eq_q_mul_j τ, hx, pow_succ]
  field_simp
  ring

theorem a_farey_integral_partition (n : ℕ) {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 1 ≤ N) :
    (a n : ℂ) = ∑ i ∈ Finset.range ((fareySet N).card-1),
      ∫ x in fareyCut N i..fareyCut N (i+1), aHorizontalIntegrand n y x := by
  calc
    _ = ∫ x in (0:ℝ)..1, aHorizontalIntegrand n y x := by
      simpa only [aHorizontalIntegrand_eq n hy] using a_horizontalIntegral n y hy
    _ = _ := farey_integral_partition (aHorizontalIntegrand_periodic n y)
      (fun a b => (aHorizontalIntegrand_continuous n hy).intervalIntegrable a b) hN

#print axioms a_farey_integral_partition
end OMA.S_oeis_a000521




open scoped Interval
open Set MeasureTheory Real
namespace JPoissonSeries

private noncomputable def U (m : ℕ) : ℝ :=
  ∫ u in (-(π/2))..(π/2), sin u ^ (2*m)

private theorem U_step (m : ℕ) : U (m+1) = ((2*(m:ℝ)+1)/(2*(m:ℝ)+2))*U m := by
  unfold U
  rw [show 2*(m+1) = 2*m+2 by omega, integral_sin_pow (n:=2*m)]
  simp [Nat.cast_mul, sin_neg, cos_neg]

private theorem U_value (m : ℕ) : U m = π * ((2*m).factorial:ℝ) /
    (4^m*(m.factorial:ℝ)^2) := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    rw [U_step, ih]
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m), Nat.factorial_succ m, pow_succ]
    push_cast
    field_simp
    ring

noncomputable def moment (j : ℕ) : ℝ :=
  ∫ u in (-1:ℝ)..1, u^j*sqrt (1-u^2)

theorem moment_odd (m : ℕ) : moment (2*m+1) = 0 := by
  unfold moment
  have H := intervalIntegral.integral_comp_neg
    (f:=fun u : ℝ => u^(2*m+1)*sqrt (1-u^2)) (a:=(-1:ℝ)) (b:=1)
  simp only [neg_neg] at H
  have he (u : ℝ) : (-u)^(2*m+1)*sqrt (1-(-u)^2) =
      -(u^(2*m+1)*sqrt (1-u^2)) := by
    rw [neg_sq, pow_succ, show (-u)^(2*m) = u^(2*m) by
      rw [pow_mul, neg_sq, ← pow_mul] ]
    ring
  simp_rw [he, intervalIntegral.integral_neg] at H
  linarith

theorem moment_even (m : ℕ) :
    moment (2*m) = (π/2)*((2*m).factorial:ℝ)/
      (4^m*(m.factorial:ℝ)*((m+1).factorial:ℝ)) := by
  have H : moment (2*m) = U m - U (m+1) := by
    unfold moment U
    calc
      _ = ∫ u in (-(π/2))..(π/2), (sin u)^(2*m)*sqrt (1-(sin u)^2)*cos u := by
        simpa [Function.comp_def, sin_pi_div_two] using
          (intervalIntegral.integral_comp_mul_deriv
            (g:=fun u : ℝ => u^(2*m)*sqrt (1-u^2))
            (a:=-(π/2)) (b:=π/2) (fun u _ => hasDerivAt_sin u)
            continuousOn_cos (by fun_prop)).symm
      _ = ∫ u in (-(π/2))..(π/2), (sin u)^(2*m)-(sin u)^(2*(m+1)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
        dsimp only
        rw [← Real.cos_eq_sqrt_one_sub_sin_sq hu.1 hu.2,
          show 2*(m+1) = 2*m+2 by omega, pow_add]
        nlinarith only [congrArg (fun v : ℝ => sin u ^ (2*m)*v) (sin_sq_add_cos_sq u)]
      _ = _ := intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
  rw [H,U_step,U_value,Nat.factorial_succ]
  push_cast
  field_simp
  ring

#print axioms moment_odd
#print axioms moment_even
end JPoissonSeries


open scoped Interval
open Set MeasureTheory Real
namespace JPoissonSeries

noncomputable def T (z : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (z*u)^j/(j.factorial:ℝ) * sqrt (1-u^2)

private theorem T_continuous (z : ℝ) (j : ℕ) : Continuous (T z j) := by
  unfold T
  fun_prop

private theorem T_norm_bound (z : ℝ) (j : ℕ) {u : ℝ} (hu : u ∈ Ioc (-1 : ℝ) 1) :
    ‖T z j u‖ ≤ |z|^j/(j.factorial:ℝ) := by
  have huv : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
  have hs : sqrt (1-u^2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1-u^2 ≤ 1 by nlinarith)
  rw [T, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)),
    abs_pow, abs_mul, mul_pow, abs_of_nonneg (sqrt_nonneg _)]
  have H := pow_le_pow_left₀ (abs_nonneg _) huv j
  calc
    _ ≤ (|z|^j*1^j/(j.factorial:ℝ))*1 := by gcongr
    _ = _ := by simp

private theorem T_summable_integral_norm (z : ℝ) :
    Summable (fun j => ∫ u in Set.Ioc (-1:ℝ) 1, ‖T z j u‖) := by
  refine ((Real.summable_pow_div_factorial |z|).mul_left 2).of_nonneg_of_le
    (fun j => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro j
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun u => ‖T z j u‖) (C:=|z|^j/(j.factorial:ℝ)) (a:=(-1:ℝ)) (b:=1)
      (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num)] at hu
        rw [norm_norm]
        exact T_norm_bound z j hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun u => norm_nonneg _)),
    intervalIntegral.integral_of_le (by norm_num)] at h
  norm_num at h
  simpa only [Real.norm_eq_abs, mul_comm (2:ℝ), div_mul_eq_mul_div] using h

private theorem Integrals_summable (z : ℝ) :
    Summable (fun j => ∫ u in (-1:ℝ)..1, T z j u) := by
  apply Summable.of_norm
  refine (T_summable_integral_norm z).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  rw [intervalIntegral.integral_of_le (by norm_num)]
  exact MeasureTheory.norm_integral_le_integral_norm _

theorem integral_exp_eq_tsum (z : ℝ) :
    (∫ u in (-1:ℝ)..1, exp (z*u)*sqrt (1-u^2)) =
      ∑' j, ∫ u in (-1:ℝ)..1, T z j u := by
  have H (u : ℝ) : (∑' j, T z j u) = exp (z*u)*sqrt (1-u^2) := by
    simpa only [T] using ((by
      simpa only [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (z*u))
      : HasSum (fun j => (z*u)^j/(j.factorial:ℝ)) (exp (z*u))).mul_right (sqrt (1-u^2))).tsum_eq
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [← H]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun j => ((T_continuous z j).intervalIntegrable (-1:ℝ) 1).1)
    (T_summable_integral_norm z)).symm

private theorem T_integral (z : ℝ) (j : ℕ) :
    (∫ u in (-1:ℝ)..1, T z j u) = (z^j/(j.factorial:ℝ))*moment j := by
  have he (u : ℝ) : T z j u = (z^j/(j.factorial:ℝ))*(u^j*sqrt (1-u^2)) := by
    unfold T
    rw [mul_pow]
    ring
  simp_rw [he, intervalIntegral.integral_const_mul, moment]

theorem poisson_integral_series (z : ℝ) :
    (2/π)*(∫ u in (-1:ℝ)..1, exp (z*u)*sqrt (1-u^2)) =
      ∑' m : ℕ, (z/2)^(2*m)/((m.factorial:ℝ)*((m+1).factorial:ℝ)) := by
  let f (j : ℕ) := ∫ u in (-1:ℝ)..1, T z j u
  have hs : Summable f := Integrals_summable z
  have he := hs.comp_injective (show Function.Injective (fun m : ℕ => 2*m) by intro a b h; dsimp only at h; omega)
  have ho := hs.comp_injective (show Function.Injective (fun m : ℕ => 2*m+1) by intro a b h; dsimp only at h; omega)
  rw [integral_exp_eq_tsum]
  change (2/π)*(∑' j, f j) = _
  rw [← tsum_even_add_odd he ho]
  have H (m : ℕ) : f (2*m+1) = 0 := by unfold f; rw [T_integral, moment_odd, mul_zero]
  simp_rw [H, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  funext m
  unfold f
  rw [T_integral, moment_even, div_pow, pow_mul (2:ℝ)]
  norm_num
  field_simp

#print axioms poisson_integral_series
end JPoissonSeries

open scoped Interval
namespace JBessel
noncomputable def poissonI₁ (z : ℝ) : ℝ :=
  (z / Real.pi) * ∫ t in (-1:ℝ)..1, Real.exp (z*t) * Real.sqrt (1-t^2)
end JBessel


open scoped Interval
namespace JBessel

theorem poissonI₁_series_normalized {z : ℝ} (hz : z ≠ 0) :
    (2/z)*poissonI₁ z =
      ∑' m : ℕ, (z/2)^(2*m)/((m.factorial:ℝ)*((m+1).factorial:ℝ)) := by
  unfold poissonI₁
  rw [← JPoissonSeries.poisson_integral_series z]
  rw [← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

#print axioms poissonI₁_series_normalized
end JBessel


open Set MeasureTheory Filter Complex
open scoped Topology FourierTransform
namespace JVerticalSeries

private noncomputable def lap (s : ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^m * Complex.exp (-s*(x:ℂ))

private theorem lap_norm (s : ℂ) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖lap s m x‖ = x^m * Real.exp (-s.re*x) := by
  simp [lap, norm_pow, Complex.norm_real, abs_of_nonneg hx, norm_exp,
    Complex.mul_re, Real.norm_eq_abs]

private theorem lap_integrable {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    IntegrableOn (lap s m) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(m:ℝ)) (b:=s.re)
    (by linarith : (-1:ℝ) < m) (by norm_num : (0:ℝ) < 1) hs
  have HC : Continuous (lap s m) := by unfold lap; fun_prop
  refine H.mono' HC.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [lap_norm s m hx.le, Real.rpow_natCast, Real.rpow_one]
  
private theorem lap_zero_atTop {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    Tendsto (lap s m) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) s.re hs
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [lap_norm s m hx, Real.rpow_natCast, neg_mul]

private theorem exp_hasDeriv (s : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-s*(t:ℂ))) (-s*Complex.exp (-s*(x:ℂ))) x := by
  have H : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h := (Complex.hasDerivAt_exp (-s*(x:ℂ))).scomp x (H.const_mul (-s))
  change HasDerivAt (Complex.exp ∘ fun t : ℝ => -s*(t:ℂ)) _ x
  simpa only [mul_one, smul_eq_mul] using h

theorem laplace_moment {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    (∫ x in Ioi (0:ℝ), lap s m x) = (m.factorial:ℂ)/s^(m+1) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  induction m with
  | zero =>
    have D (x : ℝ) (_ : x ∈ Ici (0:ℝ)) :
        HasDerivAt (lap s 0) ((-s)*lap s 0 x) x := by
      have h : lap s 0 = (fun t : ℝ => Complex.exp (-s*(t:ℂ))) := by ext t; simp [lap]
      rw [h]
      exact exp_hasDeriv s x
    have H := integral_Ioi_of_hasDerivAt_of_tendsto' D ((lap_integrable hs 0).const_mul (-s))
      (lap_zero_atTop hs 0)
    rw [integral_const_mul] at H
    have h0 : lap s 0 0 = 1 := by simp [lap]
    rw [h0, zero_sub] at H
    rw [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    apply (eq_div_iff hs0).2
    linear_combination -H
  | succ m ih =>
    let F (x : ℝ) := ((m+1:ℕ):ℂ)*lap s m x + (-s)*lap s (m+1) x
    have D (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt (lap s (m+1)) (F x) x := by
      have H : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have H₁ := (H.pow (m+1)).mul (exp_hasDeriv s x)
      have hd : ((x:ℂ)^(m+1)*(-s*Complex.exp (-s*(x:ℂ))) +
          ((m+1:ℕ):ℂ)* (x:ℂ)^(m+1-1) * 1 * Complex.exp (-s*(x:ℂ))) = F x := by
        unfold F lap
        rw [Nat.add_sub_cancel]
        ring
      have he : lap s (m+1) = ((fun t : ℝ => (t:ℂ))^(m+1))*(fun t : ℝ => Complex.exp (-s*(t:ℂ))) := rfl
      rw [he, ← hd]
      simpa only [Pi.pow_apply, add_comm] using H₁
    have hi : IntegrableOn F (Ioi 0) :=
      ((lap_integrable hs m).const_mul _).add ((lap_integrable hs (m+1)).const_mul _)
    have H := integral_Ioi_of_hasDerivAt_of_tendsto' D hi (lap_zero_atTop hs (m+1))
    unfold F at H
    rw [integral_add ((lap_integrable hs m).const_mul _) ((lap_integrable hs (m+1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at H
    have h0 : lap s (m+1) 0 = 0 := by simp [lap]
    rw [h0, sub_zero] at H
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hs0) hs0)).2
    rw [← mul_assoc, mul_right_comm _ _ s]
    have HH : (∫ x in Ioi (0:ℝ), lap s (m+1) x)*s =
        ((m+1:ℕ):ℂ)*((m.factorial:ℂ)/s^(m+1)) := by linear_combination -H
    rw [HH]
    field_simp

#print axioms laplace_moment
end JVerticalSeries


open Set MeasureTheory Filter Complex
open scoped Topology FourierTransform
namespace JVerticalSeries

private noncomputable def C : ℝ := 2*Real.pi
private theorem C_pos : 0 < C := by unfold C; positivity
private theorem C_ge_one : 1 ≤ C := by unfold C; linarith [Real.pi_gt_three]
noncomputable def L (t : ℝ) : ℂ := (C:ℂ)+(t:ℂ)*Complex.I

private theorem L_re (t : ℝ) : (L t).re = C := by simp [L, Complex.mul_re]
private theorem L_ne (t : ℝ) : L t ≠ 0 := by
  intro h
  have H := L_re t
  rw [h, Complex.zero_re] at H
  exact C_pos.ne' H.symm

private theorem L_norm_sq (t : ℝ) : ‖L t‖^2 = C^2+t^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [L, Complex.mul_re, Complex.mul_im, pow_two]

private theorem inverse_power_integrable (m : ℕ) :
    Integrable (fun t : ℝ => (1:ℂ)/(L t)^(m+2)) := by
  have HC : Continuous (fun t : ℝ => (1:ℂ)/(L t)^(m+2)) := by
    have H (t : ℝ) : (L t)^(m+2) ≠ 0 := pow_ne_zero _ (L_ne t)
    unfold L at *
    fun_prop (disch := assumption)
  refine integrable_inv_one_add_sq.mono' HC.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro t
  rw [norm_div, norm_one, norm_pow, one_div]
  have hL : 1 ≤ ‖L t‖ := by nlinarith [L_norm_sq t, C_ge_one, norm_nonneg (L t)]
  apply inv_anti₀ (by positivity)
  rw [pow_add, L_norm_sq]
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=m)) (show 0 ≤ C^2+t^2 by positivity)
  nlinarith [C_ge_one]

private noncomputable def causal (m : ℕ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (lap (C:ℂ) (m+1))

private theorem causal_fourier (m : ℕ) (ξ : ℝ) :
    𝓕 (causal m) ξ = ((m+1).factorial:ℂ)/(L (C*ξ))^(m+2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have E : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ)*Complex.I)*causal m x) =
      (Ioi (0:ℝ)).indicator (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ)*Complex.I)*lap (C:ℂ) (m+1) x) := by
    funext x
    by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [causal, hx]
  rw [E, integral_indicator measurableSet_Ioi]
  have H : (∫ x in Ioi (0:ℝ), Complex.exp (↑(-2 * Real.pi * x * ξ)*Complex.I) * lap (C:ℂ) (m+1) x)
      = ∫ x in Ioi (0:ℝ), lap (L (C*ξ)) (m+1) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    unfold lap L C
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  rw [H]
  exact laplace_moment (by rw [L_re]; exact C_pos) (m+1)

noncomputable def moment (m : ℕ) (t : ℝ) : ℂ := Complex.exp (L t)/(L t)^(m+2)

theorem vertical_moment (m : ℕ) :
    (∫ t, moment m t) = (C:ℂ)/((m+1).factorial:ℂ) := by
  have hG : Integrable (causal m) := (integrable_indicator_iff measurableSet_Ioi).2
    (lap_integrable (by simpa only [Complex.ofReal_re] using C_pos) (m+1))
  have hGI : Integrable (𝓕 (causal m)) := by
    rw [show 𝓕 (causal m) = fun ξ : ℝ => ((m+1).factorial:ℂ)/(L (C*ξ))^(m+2) by
      funext ξ; exact causal_fourier m ξ]
    simp only [div_eq_mul_inv]
    have H := (MeasureTheory.integrable_comp_mul_left_iff
      (fun t : ℝ => (1:ℂ)/(L t)^(m+2)) C_pos.ne').2 (inverse_power_integrable m)
    simpa only [one_div] using H.const_mul ((m+1).factorial:ℂ)
  have hc : ContinuousAt (causal m) 1 := by
    have H : Continuous (lap (C:ℂ) (m+1)) := by unfold lap; fun_prop
    apply H.continuousAt.congr
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)] with x hx
    exact (Set.indicator_of_mem hx _).symm
  have Inv := hG.fourierInv_fourier_eq hGI hc
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at Inv
  simp_rw [causal_fourier, smul_eq_mul] at Inv
  have hv : causal m 1 = Complex.exp (-(C:ℂ)) := by
    simp [causal, lap]
  have H (ξ : ℝ) :
      Complex.exp (↑(-2*Real.pi*ξ*(-1:ℝ))*Complex.I) *
        (((m+1).factorial:ℂ)/(L (C*ξ))^(m+2)) =
        (((m+1).factorial:ℂ)*Complex.exp (-(C:ℂ)))*moment m (C*ξ) := by
    unfold moment
    have e : Complex.exp (↑(-2*Real.pi*ξ*(-1:ℝ))*Complex.I) =
      Complex.exp (-(C:ℂ))*Complex.exp (L (C*ξ)) := by
      rw [← Complex.exp_add]
      congr 1
      unfold L C
      push_cast
      ring
    rw [e]
    ring
  simp_rw [H, integral_const_mul, hv] at Inv
  rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr C_pos.le),
    Complex.real_smul, Complex.ofReal_inv] at Inv
  have hC : (C:ℂ) ≠ 0 := by exact_mod_cast C_pos.ne'
  have hf : ((m+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  have he : Complex.exp (-(C:ℂ)) ≠ 0 := Complex.exp_ne_zero _
  apply (eq_div_iff hf).2
  field_simp [hC, he] at Inv
  linear_combination Inv

#print axioms vertical_moment
end JVerticalSeries


open Set MeasureTheory Filter Complex
open scoped Topology FourierTransform
namespace JVerticalSeries

private noncomputable def term (B : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ((B:ℂ)^m/(m.factorial:ℂ)) * moment m t

private theorem term_norm (B : ℝ) (m : ℕ) (t : ℝ) :
    ‖term B m t‖ ≤ (|B|^m/(m.factorial:ℝ))*(Real.exp C*(1+t^2)⁻¹) := by
  rw [term, moment, norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_exp, L_re]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hL : 1 ≤ ‖L t‖ := by nlinarith [L_norm_sq t, C_ge_one, norm_nonneg (L t)]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  rw [pow_add, L_norm_sq]
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=m)) (show 0 ≤ C^2+t^2 by positivity)
  nlinarith [C_ge_one]

private theorem term_cont (B : ℝ) (m : ℕ) : Continuous (term B m) := by
  have H (t : ℝ) : (L t)^(m+2) ≠ 0 := pow_ne_zero _ (L_ne t)
  unfold term moment L at *
  fun_prop (disch := assumption)

private theorem term_integrable (B : ℝ) (m : ℕ) : Integrable (term B m) := by
  have hi := (integrable_inv_one_add_sq.const_mul (Real.exp C)).const_mul (|B|^m/(m.factorial:ℝ))
  exact hi.mono' (term_cont B m).aestronglyMeasurable (Eventually.of_forall (term_norm B m))

private theorem term_integral_norm_summable (B : ℝ) :
    Summable (fun m => ∫ t, ‖term B m t‖) := by
  have hG := integrable_inv_one_add_sq.const_mul (Real.exp C)
  refine ((Real.summable_pow_div_factorial |B|).mul_right (Real.exp C*Real.pi)).of_nonneg_of_le
    (fun m => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro m
  have H := integral_mono (term_integrable B m).norm (hG.const_mul (|B|^m/(m.factorial:ℝ)))
    (term_norm B m)
  rwa [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at H

private noncomputable def density (B : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (L t+(B:ℂ)/(L t))/(L t)^2

private theorem density_eq_tsum (B : ℝ) (t : ℝ) :
    (∑' m, term B m t) = density B t := by
  have E := (NormedSpace.expSeries_div_hasSum_exp ((B:ℂ)/(L t))).mul_left
    (Complex.exp (L t)/(L t)^2)
  have H (m : ℕ) : Complex.exp (L t)/(L t)^2 * (((B:ℂ)/(L t))^m/(m.factorial:ℂ)) = term B m t := by
    unfold term moment
    rw [div_pow, pow_add]
    ring
  simpa only [← Complex.exp_eq_exp_ℂ, H, density, Complex.exp_add, div_mul_eq_mul_div, mul_comm (Complex.exp ((B:ℂ)/(L t)))] using E.tsum_eq

theorem normalized_integral_series (B : ℝ) :
    (C:ℂ)⁻¹ * (∫ t, density B t) =
       ∑' m : ℕ, (B:ℂ)^m / ((m.factorial:ℂ)*((m+1).factorial:ℂ)) := by
  simp_rw [← density_eq_tsum]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun m => term_integrable B m) (term_integral_norm_summable B), ← tsum_mul_left]
  congr 1
  funext m
  unfold term
  rw [integral_const_mul, vertical_moment]
  have hC : (C:ℂ) ≠ 0 := by exact_mod_cast C_pos.ne'
  field_simp

#print axioms normalized_integral_series
end JVerticalSeries


open scoped Interval
namespace JVerticalSeries

theorem normalized_integral_eq_poisson {z : ℝ} (hz : z ≠ 0) :
    (C:ℂ)⁻¹*(∫ t, density ((z/2)^2) t) = (((2/z)*JBessel.poissonI₁ z:ℝ):ℂ) := by
  rw [normalized_integral_series, JBessel.poissonI₁_series_normalized hz, Complex.ofReal_tsum]
  congr 1
  funext m
  push_cast
  rw [pow_mul]
  
#print axioms normalized_integral_eq_poisson
end JVerticalSeries


open scoped Interval
open Set MeasureTheory
namespace JPoleContour

noncomputable def w (y u : ℝ) : ℂ := (u:ℂ)+(y:ℂ)*Complex.I
noncomputable def s (q y u : ℝ) : ℂ := (q:ℂ)*Complex.I / w y u
noncomputable def density (B : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z+(B:ℂ)/z) / z^2
noncomputable def kernel (q y t u : ℝ) : ℂ :=
  Complex.exp (s q y u - (t:ℂ)*Complex.I*w y u)

private theorem w_ne {y : ℝ} (hy : 0 < y) (u : ℝ) : w y u ≠ 0 := by
  intro h
  have H := congrArg Complex.im h
  simp [w, Complex.mul_im] at H
  exact hy.ne' H

private theorem s_ne {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (u : ℝ) : s q y u ≠ 0 := by
  unfold s
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast hq.ne') Complex.I_ne_zero) (w_ne hy u)

theorem s_re (q y u : ℝ) : (s q y u).re = q*y/(u^2+y^2) := by
  unfold s w
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, pow_two]

theorem s_im (q y u : ℝ) : (s q y u).im = q*u/(u^2+y^2) := by
  unfold s w
  simp [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, pow_two]

theorem s_re_pos {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (u : ℝ) : 0 < (s q y u).re := by
  rw [s_re]
  positivity

theorem s_deriv {q y : ℝ} (hy : 0 < y) (u : ℝ) :
    HasDerivAt (s q y) (-(q:ℂ)*Complex.I/(w y u)^2) u := by
  have H : HasDerivAt (w y) (1:ℂ) u := (Complex.ofRealCLM.hasDerivAt).add_const _
  have HC : HasDerivAt (fun z : ℂ => (q:ℂ)*Complex.I/z)
      (-(q:ℂ)*Complex.I/(w y u)^2) (w y u) := by
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      (hasDerivAt_inv (w_ne hy u)).const_mul ((q:ℂ)*Complex.I)
  change HasDerivAt ((fun z : ℂ => (q:ℂ)*Complex.I/z) ∘ w y) _ u
  simpa only [smul_eq_mul, one_mul] using HC.scomp u H

theorem kernel_substitution {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (t u : ℝ) :
    density (q*t) (s q y u) * (-(q:ℂ)*Complex.I/(w y u)^2) =
      -( ( (q:ℂ)*Complex.I)⁻¹) * kernel q y t u := by
  have hw := w_ne hy u
  have hs := s_ne hq hy u
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : s q y u + ((q*t:ℝ):ℂ)/s q y u = s q y u - (t:ℂ)*Complex.I*w y u := by
    unfold s
    push_cast
    field_simp [hw, hq', Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  unfold density kernel
  rw [he]
  unfold s
  field_simp [hw, hq', Complex.I_ne_zero]

theorem density_differentiableOn (B : ℝ) :
    DifferentiableOn ℂ (density B) {z | 0 < z.re} := by
  intro z hz
  have hz0 : z ≠ 0 := by intro H; simp [H] at hz
  apply DifferentiableAt.differentiableWithinAt
  unfold density
  have h2 : z^2 ≠ 0 := pow_ne_zero _ hz0
  fun_prop (disch := assumption)

theorem primitive_pullback {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (t : ℝ)
    {G : ℂ → ℂ} {A B : ℝ}
    (hG : ∀ u ∈ Set.uIcc A B, HasDerivAt G (density (q*t) (s q y u)) (s q y u)) :
    (∫ u in A..B, kernel q y t u) =
      (-(q:ℂ)*Complex.I) * (G (s q y B)-G (s q y A)) := by
  have hqI : (q:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq.ne') Complex.I_ne_zero
  have HD (u : ℝ) (hu : u ∈ Set.uIcc A B) :
      HasDerivAt (fun v => (-(q:ℂ)*Complex.I) * G (s q y v)) (kernel q y t u) u := by
    have H := ((hG u hu).scomp u (s_deriv hy u)).const_mul (-(q:ℂ)*Complex.I)
    have E : (-(q:ℂ)*Complex.I) * ((-(q:ℂ)*Complex.I/(w y u)^2) • density (q*t) (s q y u)) =
        kernel q y t u := by
      rw [smul_eq_mul, mul_comm (-(q:ℂ)*Complex.I/(w y u)^2), kernel_substitution hq hy]
      rw [show -(q:ℂ)*Complex.I = -((q:ℂ)*Complex.I) by ring, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hqI, one_mul]
    simpa only [Function.comp_apply, E] using H
  have HC : Continuous (kernel q y t) := by
    unfold kernel s w
    have hh (u : ℝ) : (u:ℂ)+(y:ℂ)*Complex.I ≠ 0 := w_ne hy u
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD (HC.intervalIntegrable _ _), mul_sub]

#print axioms primitive_pullback
end JPoleContour

open scoped Interval
open Set MeasureTheory
namespace JPoleContour

theorem primitive_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.re) (B : ℝ) :
    ∃ G : ℂ → ℂ, ∀ z ∈ K, HasDerivAt G (density B z) z := by
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
    obtain ⟨r,hr,hmax⟩ := hK.exists_isMaxOn hn Complex.continuous_normSq.continuousOn
    let d := (Complex.normSq r + 1)/p.re
    have hd : 0 < d := div_pos (by linarith [Complex.normSq_nonneg r]) (hpos p hp)
    let T := Metric.ball (d:ℂ) d
    have hKT : K ⊆ T := by
      intro z hz
      have hR : p.re ≤ z.re := hmin hz
      have hS : Complex.normSq z ≤ Complex.normSq r := hmax hz
      have hd' : d*p.re = Complex.normSq r+1 := div_mul_cancel₀ _ (hpos p hp).ne'
      have hs : Complex.normSq z < 2*d*z.re := by
        nlinarith only [hS, hd', mul_le_mul_of_nonneg_left hR hd.le, Complex.normSq_nonneg r]
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      apply lt_of_pow_lt_pow_left₀ 2 hd.le
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [Complex.normSq_apply] at hs
      nlinarith
    have hT : T ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      have hh := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at hh
      have ha := (Complex.abs_re_le_norm (z-(d:ℂ))).trans_lt hh
      simp only [Complex.sub_re, Complex.ofReal_re] at ha
      exact show 0 < z.re by linarith [(abs_lt.mp ha).1]
    obtain ⟨G,hG⟩ := ((density_differentiableOn B).mono hT).isExactOn_ball
    exact ⟨G,fun z hz => hG z (hKT hz)⟩
  · exact ⟨fun _ => 0, fun z hz => (hn ⟨z,hz⟩).elim⟩

private noncomputable def horiz (b x : ℝ) : ℂ := (x:ℂ)+(b:ℂ)*Complex.I
private noncomputable def vert (c t : ℝ) : ℂ := (c:ℂ)+(t:ℂ)*Complex.I

private theorem finite_horiz {G : ℂ → ℂ} {B b a c : ℝ}
    (hd : ∀ x ∈ Set.uIcc a c, HasDerivAt G (density B (horiz b x)) (horiz b x))
    (hpos : ∀ x ∈ Set.uIcc a c, 0 < x) :
    (∫ x in a..c, density B (horiz b x)) = G (horiz b c)-G (horiz b a) := by
  have H (x : ℝ) : HasDerivAt (horiz b) (1:ℂ) x := Complex.ofRealCLM.hasDerivAt.add_const _
  have HI : ContinuousOn (fun x => density B (horiz b x)) (Set.uIcc a c) :=
    (density_differentiableOn B).continuousOn.comp (by unfold horiz; fun_prop) (by
      intro x hx
      simpa [horiz, Complex.mul_re] using hpos x hx)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G ∘ horiz b) (fun x hx => ?_) HI.intervalIntegrable
  simpa only [Function.comp_apply, smul_eq_mul, one_mul] using (hd x hx).scomp x (H x)

private theorem finite_vert {G : ℂ → ℂ} {B c a b : ℝ} (hc : 0 < c)
    (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt G (density B (vert c x)) (vert c x)) :
    (∫ x in a..b, Complex.I * density B (vert c x)) = G (vert c b)-G (vert c a) := by
  have HI : Continuous (fun x => density B (vert c x)) :=
    (density_differentiableOn B).continuousOn.comp_continuous (by unfold vert; fun_prop)
      (by intro x; simpa [vert, Complex.mul_re] using hc)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G ∘ vert c) (fun x hx => ?_)
    ((HI.const_mul Complex.I).intervalIntegrable _ _)
  have D : HasDerivAt (vert c) Complex.I x := by
    unfold vert
    have D₀ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul] using (D₀.mul_const Complex.I).const_add (c:ℂ)
  simpa only [Function.comp_apply, smul_eq_mul] using (hd x hx).scomp x D

#print axioms primitive_on_compact
end JPoleContour

open scoped Interval
open Set MeasureTheory
namespace JPoleContour

theorem finite_deformation {q y a c : ℝ} (hq : 0 < q) (hy : 0 < y)
    (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    let r := q*y/(a^2+y^2)
    let R := q*a/(a^2+y^2)
    (∫ u in -a..a, kernel q y t u) =
      (q:ℂ)*(∫ v in -R..R, density (q*t) (vert c v)) +
      (-(q:ℂ)*Complex.I)*((∫ x in r..c, density (q*t) (horiz (-R) x)) +
        (∫ x in c..r, density (q*t) (horiz R x))) := by
  dsimp only
  let r := q*y/(a^2+y^2)
  let R := q*a/(a^2+y^2)
  have hr : 0 < r := by unfold r; positivity
  let K₁ := (s q y) '' Set.uIcc (-a) a
  let K₂ := (horiz (-R)) '' Set.uIcc r c
  let K₃ := (vert c) '' Set.uIcc (-R) R
  let K₄ := (horiz R) '' Set.uIcc c r
  let K := ((K₁ ∪ K₂) ∪ K₃) ∪ K₄
  have Hs : Continuous (s q y) := continuous_iff_continuousAt.mpr fun u => (s_deriv hy u).continuousAt
  have Hh (b : ℝ) : Continuous (horiz b) := by unfold horiz; fun_prop
  have Hv : Continuous (vert c) := by unfold vert; fun_prop
  have hK : IsCompact K :=
    (((isCompact_uIcc.image Hs).union (isCompact_uIcc.image (Hh _))).union
        (isCompact_uIcc.image Hv)).union (isCompact_uIcc.image (Hh _))
  have HP (x v : ℝ) (hx : 0 < x) (hv : 0 < v) {w : ℝ} (hw : w ∈ Set.uIcc x v) : 0 < w :=
    (lt_min hx hv).trans_le hw.1
  obtain ⟨G,hG⟩ := primitive_on_compact hK (B:=q*t) (by
    intro z hz
    rcases hz with ((h|h)|h)|h
    · obtain ⟨u,_,rfl⟩ := h
      exact s_re_pos hq hy u
    · obtain ⟨u,hu,rfl⟩ := h
      simpa [horiz, Complex.mul_re] using HP r c hr hc hu
    · obtain ⟨u,_,rfl⟩ := h
      simpa [vert, Complex.mul_re] using hc
    · obtain ⟨u,hu,rfl⟩ := h
      simpa [horiz, Complex.mul_re] using HP c r hc hr hu)
  have E₁ := primitive_pullback hq hy t (A:= -a) (B:=a) (G:=G)
    (fun u hu => hG _ (Or.inl (Or.inl (Or.inl ⟨u,hu,rfl⟩))))
  have E₂ := finite_horiz (G:=G) (a:=r) (c:=c) (b:= -R)
    (fun u hu => hG _ (Or.inl (Or.inl (Or.inr ⟨u,hu,rfl⟩)))) (fun _ hu => HP r c hr hc hu)
  have E₃ := finite_vert (G:=G) (a:= -R) (b:=R) hc
    (fun u hu => hG _ (Or.inl (Or.inr ⟨u,hu,rfl⟩)))
  have E₄ := finite_horiz (G:=G) (a:=c) (c:=r) (b:=R)
    (fun u hu => hG _ (Or.inr ⟨u,hu,rfl⟩)) (fun _ hu => HP c r hc hr hu)
  have hl : s q y (-a) = horiz (-R) r := by
    apply Complex.ext
    · rw [s_re]; simp only [r, horiz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, neg_sq]
    · rw [s_im]; simp only [R, horiz, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add, neg_sq, mul_neg, neg_div]
  have hh : s q y a = horiz R r := by
    apply Complex.ext
    · rw [s_re]; simp only [r, horiz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · rw [s_im]; simp only [R, horiz, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
  change (∫ u in -a..a, kernel q y t u) =
    (q:ℂ)*(∫ v in -R..R, density (q*t) (vert c v)) +
      (-(q:ℂ)*Complex.I)*((∫ x in r..c, density (q*t) (horiz (-R) x)) +
        (∫ x in c..r, density (q*t) (horiz R x)))
  rw [E₁, hl, hh, E₂, E₄]
  have hI : (-(q:ℂ)*Complex.I) * Complex.I = (q:ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]
    ring
  rw [intervalIntegral.integral_const_mul] at E₃
  have HV := congrArg (fun z : ℂ => (-(q:ℂ)*Complex.I)*z) E₃
  rw [← mul_assoc, hI] at HV
  rw [HV]
  simp only [vert, horiz]
  ring

#print axioms finite_deformation
end JPoleContour

open scoped Interval
open Set MeasureTheory
namespace JPoleContour

private theorem density_norm_le {B c x v : ℝ} (hB : 0 ≤ B)
    (hx : 1 ≤ x) (hxc : x ≤ c) :
    ‖density B (horiz v x)‖ ≤ Real.exp (c+B)*(1+v^2)⁻¹ := by
  let z := horiz v x
  have hre : z.re = x := by simp [z, horiz, Complex.mul_re]
  have him : z.im = v := by simp [z, horiz, Complex.mul_im]
  have hn : ‖z‖^2 = x^2+v^2 := by rw [Complex.sq_norm, Complex.normSq_apply, hre,him]; ring
  have hd : Complex.normSq z = x^2+v^2 := by rw [Complex.normSq_eq_norm_sq, hn]
  have hD : 0 < x^2+v^2 := by nlinarith
  have h1 : B*x/(x^2+v^2) ≤ B := by
    apply (div_le_iff₀ hD).2
    have H : x ≤ x^2+v^2 := by nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-1 by linarith)]
    exact mul_le_mul_of_nonneg_left H hB
  have hExp : (z+(B:ℂ)/z).re ≤ c+B := by
    rw [Complex.add_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hre, hd]
    simp only [zero_mul, zero_div, add_zero]
    linarith
  unfold density
  change ‖Complex.exp (z+(B:ℂ)/z) / z^2‖ ≤ _
  rw [norm_div, Complex.norm_exp, norm_pow, hn, div_eq_mul_inv]
  apply mul_le_mul (Real.exp_le_exp.mpr hExp) _ (inv_nonneg.mpr hD.le) (Real.exp_pos _).le
  apply inv_anti₀ (by positivity)
  nlinarith

theorem finite_deformation_error {q y a c : ℝ} (hq : 0 < q) (hy : 0 < y)
    (ha : 0 < a) (hc : 1 ≤ c) {t : ℝ} (ht : 0 ≤ t)
    (hr₁ : 1 ≤ q*y/(a^2+y^2)) (hr₂ : q*y/(a^2+y^2) ≤ c) :
    let R := q*a/(a^2+y^2)
    ‖(∫ u in -a..a, kernel q y t u) -
      (q:ℂ)*(∫ v in -R..R, density (q*t) (vert c v))‖ ≤
      2*q*c*Real.exp (c+q*t)*(1+R^2)⁻¹ := by
  dsimp only
  let r := q*y/(a^2+y^2)
  let R := q*a/(a^2+y^2)
  let M := Real.exp (c+q*t)*(1+R^2)⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  have H (v : ℝ) (hv : v^2 = R^2) :
      ‖∫ x in r..c, density (q*t) (horiz v x)‖ ≤ M*c := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) (fun u hu => ?_)).trans ?_
    · rw [Set.uIoc_of_le hr₂] at hu
      have hh := density_norm_le (mul_nonneg hq.le ht) (hr₁.trans hu.1.le) hu.2 (v:=v)
      simpa only [hv, M] using hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hr₂)]
      exact mul_le_mul_of_nonneg_left (by linarith) hM
  have Hup : ‖∫ x in c..r, density (q*t) (horiz R x)‖ ≤ M*c := by
    rw [intervalIntegral.integral_symm, norm_neg]
    exact H R rfl
  have Hlo : ‖∫ x in r..c, density (q*t) (horiz (-R) x)‖ ≤ M*c := H (-R) (by ring)
  rw [finite_deformation (c:=c) hq hy ha (by linarith) t]
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hq.le, Complex.norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add Hlo Hup)) hq.le).trans_eq ?_
  unfold M
  ring

theorem density_vert_integrable {B c : ℝ} (hB : 0 ≤ B) (hc : 1 ≤ c) :
    Integrable (fun v => density B (vert c v)) := by
  have H : Continuous (fun v => density B (vert c v)) :=
    (density_differentiableOn B).continuousOn.comp_continuous (by unfold vert; fun_prop)
      (by intro x; simpa [vert, Complex.mul_re] using (show 0 < c by linarith))
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (c+B))).mono' H.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun v => density_norm_le hB hc le_rfl (v:=v)

theorem density_vert_finite_norm {B c R : ℝ} (hB : 0 ≤ B) (hc : 1 ≤ c) (hR : 0 ≤ R) :
    ‖∫ v in -R..R, density B (vert c v)‖ ≤ Real.exp (c+B)*Real.pi := by
  have hab : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  let g (v : ℝ) := Real.exp (c+B)*(1+v^2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  calc
    _ ≤ ∫ v in Set.Ioc (-R) R, g v := by
      exact setIntegral_mono_on (density_vert_integrable hB hc).norm.integrableOn hg.integrableOn
        measurableSet_Ioc (fun v _ => density_norm_le hB hc le_rfl (v:=v))
    _ ≤ ∫ v, g v := by
      exact setIntegral_le_integral hg (Filter.Eventually.of_forall (fun _ => by unfold g; positivity))
    _ = _ := by unfold g; rw [integral_const_mul, integral_univ_inv_one_add_sq]

#print axioms finite_deformation_error
#print axioms density_vert_finite_norm
end JPoleContour

open scoped Interval
open Set MeasureTheory Filter
namespace JPoleContour

theorem finite_majorant {q y a c : ℝ} (hq : 0 < q) (hy : 0 < y)
    (ha : 0 < a) (hc : 1 ≤ c) {t : ℝ} (ht : 0 ≤ t)
    (hr₁ : 1 ≤ q*y/(a^2+y^2)) (hr₂ : q*y/(a^2+y^2) ≤ c) :
    ‖∫ u in -a..a, kernel q y t u‖ ≤ q*Real.exp (c+q*t)*(Real.pi+2*c) := by
  let R := q*a/(a^2+y^2)
  let J := ∫ u in -a..a, kernel q y t u
  let V := (q:ℂ)*(∫ v in -R..R, density (q*t) (vert c v))
  have hR : 0 ≤ R := by unfold R; positivity
  have invl : (1+R^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have he : ‖J-V‖ ≤ 2*q*c*Real.exp (c+q*t) := by
    refine (finite_deformation_error hq hy ha hc ht hr₁ hr₂).trans ?_
    change 2*q*c*Real.exp (c+q*t)*(1+R^2)⁻¹ ≤ _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left invl
      (show 0 ≤ 2*q*c*Real.exp (c+q*t) by positivity)
  have hv : ‖V‖ ≤ q*(Real.exp (c+q*t)*Real.pi) := by
    unfold V
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left (density_vert_finite_norm (mul_nonneg hq.le ht) hc hR) hq.le
  change ‖J‖ ≤ _
  calc
    ‖J‖ = ‖(J-V)+V‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add he hv
    _ = _ := by ring

noncomputable def J (k N : ℕ) (n : ℕ) : ℂ :=
  ∫ u in -(1/((k:ℝ)*(N:ℝ)))..(1/((k:ℝ)*(N:ℝ))),
    kernel (2*Real.pi/(k:ℝ)^2) (((N:ℝ)^2)⁻¹) (2*Real.pi*(n:ℝ)) u

private theorem endpoint_bounds {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    let q := 2*Real.pi/(k:ℝ)^2
    let y := ((N:ℝ)^2)⁻¹
    let a := 1/((k:ℝ)*(N:ℝ))
    1 ≤ q*y/(a^2+y^2) ∧ q*y/(a^2+y^2) ≤ 2*Real.pi := by
  dsimp only
  have hK : 0 < (k:ℝ) := by positivity
  have hN0 : 0 < N := hk.trans_le hkN
  have hN : 0 < (N:ℝ) := by positivity
  have hkN' : (k:ℝ) ≤ N := by exact_mod_cast hkN
  have hD : 0 < (N:ℝ)^2+(k:ℝ)^2 := by positivity
  have he : (2*Real.pi/(k:ℝ)^2)*((N:ℝ)^2)⁻¹/
      ((1/((k:ℝ)*(N:ℝ)))^2+(((N:ℝ)^2)⁻¹)^2) =
      2*Real.pi*(N:ℝ)^2/((N:ℝ)^2+(k:ℝ)^2) := by
    field_simp
  rw [he]
  have H := pow_le_pow_left₀ hK.le hkN' 2
  constructor
  · apply (le_div_iff₀ hD).2
    nlinarith [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sq_nonneg (N:ℝ))]
  · apply (div_le_iff₀ hD).2
    nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sq_nonneg (k:ℝ))]

theorem J_majorant {k N n : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    ‖J k N n‖ ≤ (2*Real.pi*Real.exp (2*Real.pi+4*Real.pi^2*(n:ℝ))*(5*Real.pi))/(k:ℝ)^2 := by
  have hN : 0 < N := hk.trans_le hkN
  have hK : (0:ℝ) < k := by positivity
  have hK1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let q := 2*Real.pi/(k:ℝ)^2
  let t := 2*Real.pi*(n:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : q*t ≤ 4*Real.pi^2*(n:ℝ) := by
    unfold q t
    have H := div_le_self (show 0 ≤ 2*Real.pi by positivity) (one_le_pow₀ hK1 (n:=2))
    exact (mul_le_mul_of_nonneg_right H ht).trans_eq (by ring)
  obtain ⟨hl,hu⟩ := endpoint_bounds hk hkN
  unfold J
  refine (finite_majorant hq (by positivity) (by positivity) (by linarith [Real.pi_gt_three]) ht hl hu).trans ?_
  calc
    _ ≤ q * Real.exp (2*Real.pi+4*Real.pi^2*(n:ℝ)) * (Real.pi+2*(2*Real.pi)) := by
      gcongr
    _ = _ := by unfold q; ring

#print axioms J_majorant
end JPoleContour

open scoped Interval
open Set MeasureTheory Filter
namespace JPoleContour

noncomputable def verticalValue (k n : ℕ) : ℂ :=
  ((2*Real.pi/(k:ℝ)^2:ℝ):ℂ) *
    ∫ v : ℝ, density ((2*Real.pi/(k:ℝ)^2)*(2*Real.pi*(n:ℝ))) (vert (2*Real.pi) v)

theorem J_tendsto_vertical {k n : ℕ} (hk : 0 < k) :
    Tendsto (fun N => J k N n) atTop (nhds (verticalValue k n)) := by
  let c := 2*Real.pi
  let q := c/(k:ℝ)^2
  let t := c*(n:ℝ)
  let a (N : ℕ) := 1/((k:ℝ)*(N:ℝ))
  let y (N : ℕ) := ((N:ℝ)^2)⁻¹
  let R (N : ℕ) := q*a N/((a N)^2+(y N)^2)
  have hc : 1 ≤ c := by unfold c; linarith [Real.pi_gt_three]
  have hK : 0 < (k:ℝ) := by positivity
  have hq : 0 < q := by unfold q c; positivity
  have ht : 0 ≤ t := by unfold t c; positivity
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁:=fun N : ℕ => (Real.pi/(k:ℝ))*(N:ℝ)) ?_
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop k] with N hN
    have hN0 : 0 < N := hk.trans_le hN
    have hN' : (0:ℝ) < N := by positivity
    have hNK : (k:ℝ) ≤ N := by exact_mod_cast hN
    have he : R N = 2*Real.pi*(N:ℝ)^3/((k:ℝ)*((N:ℝ)^2+(k:ℝ)^2)) := by
      unfold R q c a y
      field_simp
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)*((N:ℝ)^2+(k:ℝ)^2))).2
    have H := pow_le_pow_left₀ hK.le hNK 2
    have G := mul_le_mul_of_nonneg_left H (show 0 ≤ Real.pi*(N:ℝ) by positivity)
    calc
      _ = Real.pi*(N:ℝ)*((N:ℝ)^2+(k:ℝ)^2) := by field_simp
      _ ≤ _ := by nlinarith only [G]
  let V (N : ℕ) := (q:ℂ)*(∫ v in -(R N)..R N, density (q*t) (vert c v))
  have hV : Tendsto V atTop (nhds (verticalValue k n)) := by
    exact (intervalIntegral_tendsto_integral (density_vert_integrable (mul_nonneg hq.le ht) hc)
      (tendsto_neg_atTop_atBot.comp hR) hR).const_mul _
  have hx : Tendsto (fun N => 1+(R N)^2) atTop atTop :=
    tendsto_atTop_mono (fun N => by nlinarith [sq_nonneg (R N - 1/2)]) hR
  have hE := hx.inv_tendsto_atTop.const_mul (2*q*c*Real.exp (c+q*t))
  simp only [mul_zero] at hE
  have herr : Tendsto (fun N => J k N n - V N) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    have hN' : 0 < N := hk.trans_le hN
    have hy : 0 < y N := by unfold y; positivity
    have ha : 0 < a N := by unfold a; positivity
    exact finite_deformation_error hq hy ha hc ht (endpoint_bounds hk hN).1 (endpoint_bounds hk hN).2
  simpa only [sub_add_cancel, zero_add] using herr.add hV

#print axioms J_tendsto_vertical
end JPoleContour

namespace JPoleContour

theorem verticalValue_eq_bessel {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    verticalValue k n =
      ((2*Real.pi/(Real.sqrt (n:ℝ)*(k:ℝ)) *
        JBessel.poissonI₁ (4*Real.pi*Real.sqrt (n:ℝ)/(k:ℝ)) : ℝ):ℂ) := by
  let z := 4*Real.pi*Real.sqrt (n:ℝ)/(k:ℝ)
  let c := JVerticalSeries.C
  let q := c/(k:ℝ)^2
  have hK : 0 < (k:ℝ) := by positivity
  have hN : 0 < (n:ℝ) := by positivity
  have hz : 0 < z := by unfold z; positivity
  have hc : 0 < c := JVerticalSeries.C_pos
  have hb : q*(c*(n:ℝ)) = (z/2)^2 := by
    unfold q c JVerticalSeries.C z
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have HV := JVerticalSeries.normalized_integral_eq_poisson hz.ne'
  have hc0 : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have H := congrArg (fun x : ℂ => (c:ℂ)*x) HV
  change (c:ℂ)*((c:ℂ)⁻¹*(∫ t, JVerticalSeries.density ((z/2)^2) t)) = _ at H
  rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at H
  change (q:ℂ)*(∫ v, JVerticalSeries.density (q*(c*(n:ℝ))) v) = _
  rw [hb, H, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hN
  unfold q c JVerticalSeries.C z
  field_simp; ring

#print axioms verticalValue_eq_bessel
end JPoleContour



set_option maxHeartbeats 1500000

open Finset MeasureTheory Set

namespace JDivisor

noncomputable def w (n : ℕ) : ℝ := (n:ℝ) ^ (-5/4:ℝ)
noncomputable def v (n : ℕ) : ℝ := (n.divisors.card : ℝ) * w n

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity
private theorem v_nonneg (n : ℕ) : 0 ≤ v n := mul_nonneg (Nat.cast_nonneg _) (w_nonneg _)

private theorem quarter_pow4 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4:ℝ))^4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem telescoping_bound {x : ℝ} (hx : 0 < x) :
    (x+1) ^ (-5/4:ℝ) ≤ 4 * (x^(-1/4:ℝ) - (x+1)^(-1/4:ℝ)) := by
  let a := x^(1/4:ℝ)
  let b := (x+1)^(1/4:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hx1 : 0 < x+1 := by linarith
  have hb : 0 < b := Real.rpow_pos_of_pos hx1 _
  have hab : a ≤ b := Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
  have h4a : a^4 = x := quarter_pow4 hx.le
  have h4b : b^4 = x+1 := quarter_pow4 hx1.le
  let P := b^3+b^2*a+b*a^2+a^3
  have hP : P ≤ 4*b^3 := by
    have ha3 : a^3 ≤ b^3 := pow_le_pow_left₀ ha.le hab 3
    have ha2 : a^2 ≤ b^2 := pow_le_pow_left₀ ha.le hab 2
    have h1 := mul_le_mul_of_nonneg_left hab (sq_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left ha2 hb.le
    dsimp [P]
    nlinarith only [ha3, h1, h2]
  have hid : (b-a)*P = 1 := by
    calc
      _ = b^4-a^4 := by dsimp [P]; ring
      _ = 1 := by rw [h4a,h4b]; ring
  have habP : a*b*P ≤ 4*b^5 := by
    calc
      _ ≤ a*b*(4*b^3) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ b*b*(4*b^3) := by gcongr
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_left habP (sub_nonneg.mpr hab)
  have hgoal : a*b ≤ 4*(b-a)*b^5 := by
    calc
      _ = (b-a)*(a*b*P) := by
        rw [show (b-a)*(a*b*P) = a*b*((b-a)*P) by ring, hid, mul_one]
      _ ≤ (b-a)*(4*b^5) := hprod
      _ = _ := by ring
  have hb5 : (x+1)^(-5/4:ℝ) = 1/b^5 := by
    rw [show (-5/4:ℝ) = -(1/4*((5:ℕ):ℝ)) by norm_num,
      Real.rpow_neg hx1.le, Real.rpow_mul_natCast hx1.le]
    simp [b, one_div]
  have han : x^(-1/4:ℝ) = a⁻¹ := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hx.le]
  have hbn : (x+1)^(-1/4:ℝ) = b⁻¹ := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hx1.le]
  rw [hb5, han, hbn]
  have he : 4*(a⁻¹-b⁻¹) = (4*(b-a))/(a*b) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul] using hgoal

private theorem w_tail_partial (N : ℕ) :
    (∑ j ∈ Finset.range N, w (j+2)) ≤ 4*(1-((N:ℝ)+1)^(-1/4:ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := telescoping_bound (x := (N:ℝ)+1) (by positivity)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    unfold w
    rw [Nat.cast_add, Nat.cast_ofNat]
    have he : (N:ℝ)+2 = (N:ℝ)+1+1 := by ring
    rw [he]
    change (∑ j ∈ Finset.range N, w (j+2)) + ((N:ℝ)+1+1)^(-5/4:ℝ) ≤ _
    linarith only [ih,h]

theorem w_sum : Summable w ∧ (∑' n, w n) ≤ 5 := by
  have htail (N : ℕ) : (∑ j ∈ Finset.range N, w (j+2)) ≤ 4 := by
    have h := w_tail_partial N
    have hp : 0 ≤ ((N:ℝ)+1)^(-1/4:ℝ) := by positivity
    linarith
  have hs : Summable (fun j => w (j+2)) := summable_of_sum_range_le (fun _ => w_nonneg _) htail
  have ht := hs.tsum_le_of_sum_range_le htail
  have hsw : Summable w := (summable_nat_add_iff 2).1 hs
  have hadd := hsw.sum_add_tsum_nat_add 2
  have h0 : w 0 = 0 := by norm_num [w, Real.zero_rpow]
  have h1 : w 1 = 1 := by norm_num [w]
  rw [show (∑ i ∈ Finset.range 2, w i) = 1 by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, zero_add] ] at hadd
  exact ⟨hsw, by linarith⟩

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

theorem tau_partial (N : ℕ) : (∑ n ∈ Finset.range N, v n) ≤ 25 := by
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
  have hw : (∑ i ∈ R, w i) ≤ 5 :=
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

theorem tau_tail : Summable (fun j => v (j+2)) ∧ (∑' j, v (j+2)) ≤ 24 := by
  have hs : Summable v := summable_of_sum_range_le v_nonneg tau_partial
  have hT : (∑' n, v n) ≤ 25 := Real.tsum_le_of_sum_range_le v_nonneg tau_partial
  have hadd := hs.sum_add_tsum_nat_add 2
  have h0 : v 0 = 0 := by norm_num [v, w]
  have h1 : v 1 = 1 := by norm_num [v, w]
  rw [show (∑ i ∈ Finset.range 2, v i) = 1 by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, zero_add] ] at hadd
  exact ⟨(summable_nat_add_iff 2).2 hs, by linarith⟩

theorem weighted_budget {A : ℕ → ℝ}
    (hA : ∀ k : ℕ, 2 ≤ k → |A k| ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)) :
    Summable (fun j : ℕ => |A (j+2)|/((j:ℝ)+2)^2) ∧
      (∑' j : ℕ, |A (j+2)|/((j:ℝ)+2)^2) ≤ 48 := by
  have hDom (j : ℕ) : |A (j+2)|/((j:ℝ)+2)^2 ≤ 2*v (j+2) := by
    have hk : (0:ℝ) < ((j+2:ℕ):ℝ) := by positivity
    rw [← show ((j+2:ℕ):ℝ) = (j:ℝ)+2 by norm_num]
    refine (div_le_div_of_nonneg_right (hA _ (by omega)) (by positivity)).trans_eq ?_
    unfold v w
    rw [show (-5/4:ℝ) = 3/4 - ((2:ℕ):ℝ) by norm_num, Real.rpow_sub_natCast hk.ne']
    ring
  have hS : Summable (fun j => 2*v (j+2)) := tau_tail.1.mul_left _
  have hs := Summable.of_nonneg_of_le (fun j => by positivity) hDom hS
  refine ⟨hs, (hs.tsum_le_tsum hDom hS).trans ?_⟩
  rw [tsum_mul_left]
  linarith [tau_tail.2]

#print axioms telescoping_bound
#print axioms tau_tail
#print axioms weighted_budget
end JDivisor

open scoped BigOperators Topology
open Filter
namespace JPoleContour

noncomputable def alignedSum (A : ℕ → ℂ) (n N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, A (j+1)*J (j+1) N n

theorem alignedSum_limit (A : ℕ → ℂ) (n : ℕ) (hn : 0 < n)
    (hA : Summable (fun j : ℕ => ‖A (j+1)‖/((j+1:ℕ):ℝ)^2)) :
    Tendsto (alignedSum A n) atTop (nhds (∑' j : ℕ,
      A (j+1) * ((2*Real.pi/(Real.sqrt (n:ℝ)*((j+1:ℕ):ℝ)) *
        JBessel.poissonI₁ (4*Real.pi*Real.sqrt (n:ℝ)/((j+1:ℕ):ℝ)) : ℝ):ℂ))) := by
  let f (N j : ℕ) := if j<N then A (j+1)*J (j+1) N n else 0
  let K := 2*Real.pi*Real.exp (2*Real.pi+4*Real.pi^2*(n:ℝ))*(5*Real.pi)
  have he (N : ℕ) : alignedSum A n N = ∑' j, f N j := by
    rw [tsum_eq_sum (s:=Finset.range N)]
    · unfold alignedSum
      apply Finset.sum_congr rfl
      intro j hj
      simp only [f, if_pos (Finset.mem_range.mp hj)]
    · intro j hj
      have h : ¬ j < N := fun h => hj (Finset.mem_range.mpr h)
      simp [f,h]
  rw [show alignedSum A n = (fun N => ∑' j, f N j) by funext N; exact he N]
  refine tendsto_tsum_of_dominated_convergence (hA.mul_left K) ?_ ?_
  · intro j
    have H := (J_tendsto_vertical (k:=j+1) (n:=n) (by omega)).const_mul (A (j+1))
    rw [verticalValue_eq_bessel (by omega) hn] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    exact (if_pos hN).symm
  · apply Eventually.of_forall
    intro N j
    have hk : 0 < (j+1:ℕ) := by omega
    by_cases h : j < N
    · simp only [f, if_pos h, norm_mul]
      exact (mul_le_mul_of_nonneg_left (J_majorant hk (by omega)) (norm_nonneg _)).trans_eq (by ring)
    · simp only [f, if_neg h, norm_zero]
      unfold K
      positivity

theorem alignedSum_limit_from_divisor (A : ℕ → ℂ) (n : ℕ) (hn : 0 < n)
    (hA : ∀ k : ℕ, 0 < k → ‖A k‖ ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ)) :
    Tendsto (alignedSum A n) atTop (nhds (∑' j : ℕ,
      A (j+1) * ((2*Real.pi/(Real.sqrt (n:ℝ)*((j+1:ℕ):ℝ)) *
        JBessel.poissonI₁ (4*Real.pi*Real.sqrt (n:ℝ)/((j+1:ℕ):ℝ)) : ℝ):ℂ))) := by
  apply alignedSum_limit A n hn
  have H := JDivisor.weighted_budget (A := fun k => ‖A k‖) (by
    intro k hk
    simpa only [abs_of_nonneg (norm_nonneg _)] using hA k (by omega))
  apply (summable_nat_add_iff 1).1
  simpa only [abs_of_nonneg (norm_nonneg _), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
    show (1:ℝ)+1=2 by norm_num, show (1:ℕ)+1=2 by decide] using H.1

#print axioms alignedSum_limit_from_divisor
end JPoleContour


open scoped BigOperators
namespace OMA.S_oeis_a000521

private abbrev FareyIndices (N : ℕ) := Σ k : Fin N, (ZMod (k.val+1))ˣ

private def unitFrac (N : ℕ) (v : FareyIndices N) : ℚ :=
  (v.2.val.val:ℚ)/(v.1.val+1:ℕ)

private theorem unitFrac_data {N : ℕ} (v : FareyIndices N) :
    (unitFrac N v).num = (v.2.val.val:ℤ) ∧ (unitFrac N v).den = v.1.val+1 := by
  let k := v.1.val+1
  let h := v.2.val.val
  have hc : h.Coprime k := by
    apply (ZMod.isUnit_iff_coprime _ _).1
    have H : (h:ZMod k) = v.2.val := ZMod.natCast_zmod_val _
    rw [H]
    exact v.2.isUnit
  have hc' : (h:ℤ).natAbs.Coprime (k:ℤ).natAbs := by simpa using hc
  have hk : (0:ℤ) < (k:ℤ) := by dsimp [k]; positivity
  change (((h:ℚ)/k).num = (h:ℤ)) ∧ ((h:ℚ)/k).den = k
  constructor
  · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hk hc'
  · exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hk hc')

private theorem unitFrac_inj (N : ℕ) : Function.Injective (unitFrac N) := by
  intro v w H
  obtain ⟨i,u⟩ := v
  obtain ⟨j,v⟩ := w
  have hd := congrArg Rat.den H
  rw [(unitFrac_data ⟨i,u⟩).2, (unitFrac_data ⟨j,v⟩).2] at hd
  change i.val+1 = j.val+1 at hd
  have hij : i = j := Fin.ext (by omega)
  subst j
  have hc := congrArg Rat.num H
  rw [(unitFrac_data ⟨i,u⟩).1, (unitFrac_data ⟨i,v⟩).1] at hc
  have he : u = v := Units.ext (ZMod.val_injective _ (Int.ofNat_inj.mp hc))
  rw [he]

private theorem unitFrac_range {N : ℕ} (r : ℚ) :
    r ∈ Set.range (unitFrac N) ↔ r ∈ fareySet N ∧ r < 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    have H := unitFrac_data v
    have ht := ZMod.val_lt v.2.val
    constructor
    · rw [mem_fareySet, H.1, H.2]
      exact ⟨by positivity,by exact_mod_cast ht.le, by have := v.1.isLt; omega⟩
    · unfold unitFrac
      apply (div_lt_one (by positivity)).2
      exact_mod_cast ht
  · rintro ⟨h,hr⟩
    obtain ⟨h0,h1,hN⟩ := mem_fareySet.1 h
    let j : Fin N := ⟨r.den-1, by have := r.den_pos; omega⟩
    have hj : j.val+1 = r.den := by dsimp [j]; have := r.den_pos; omega
    let a := r.num.toNat
    have ha : (a:ℤ) = r.num := Int.toNat_of_nonneg h0
    have hc : a.Coprime (j.val+1) := by
      rw [hj]
      have he : a = r.num.natAbs := Int.ofNat_inj.mp (ha.trans (Int.natAbs_of_nonneg h0).symm)
      rw [he]
      exact r.reduced
    let u : (ZMod (j.val+1))ˣ := ZMod.unitOfCoprime a hc
    have hlt : a < j.val+1 := by
      rw [hj]
      have E : (a:ℚ)/r.den = r := by
        rw [← Int.cast_natCast, ha, Rat.num_div_den]
      rw [← E] at hr
      exact_mod_cast ((div_lt_one (by positivity)).1 hr)
    refine ⟨⟨j,u⟩,?_⟩
    change ((u.val.val:ℕ):ℚ)/(j.val+1:ℕ) = r
    rw [show u.val = (a:ZMod (j.val+1)) from rfl, ZMod.val_natCast_of_lt hlt, hj,
      ← Int.cast_natCast, ha, Rat.num_div_den]

private theorem fareyAt_inj_on {N i j : ℕ}
    (hi : i < (fareySet N).card) (hj : j < (fareySet N).card)
    (h : fareyAt N i = fareyAt N j) : i = j := by
  have H := (fareySet N).orderEmbOfFin rfl |>.injective
    (by simpa only [fareyAt, dif_pos hi, dif_pos hj] using h)
  exact congrArg Fin.val H

private theorem fareyAt_range_short {N : ℕ} (hN : 1 ≤ N) (r : ℚ) :
    r ∈ Set.range (fun i : Fin ((fareySet N).card-1) => fareyAt N i.val) ↔
      r ∈ fareySet N ∧ r < 1 := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < (fareySet N).card := by have := i.isLt; omega
    have hne : fareyAt N i.val ≠ 1 := by
      intro H
      rw [← fareyAt_last hN] at H
      have := fareyAt_inj_on hi (by omega) H
      have := i.isLt
      omega
    refine ⟨fareyAt_mem hi, lt_of_le_of_ne (fareySet_between (fareyAt_mem hi)).2 hne⟩
  · rintro ⟨hm,hl⟩
    obtain ⟨i,hi⟩ := (fareySet N).range_orderEmbOfFin rfl ▸ (show r ∈ (fareySet N : Set ℚ) from hm)
    have h : fareyAt N i.val = r := by simpa only [fareyAt, dif_pos i.isLt] using hi
    have ht : i.val < (fareySet N).card-1 := by
      by_contra! hh
      have he : i.val = (fareySet N).card-1 := by have := i.isLt; omega
      rw [he, fareyAt_last hN] at h
      rw [← h] at hl
      exact (lt_irrefl _ hl)
    exact ⟨⟨i.val,ht⟩,h⟩

private theorem fareyCandidate_exists {N : ℕ} (hN : 1 ≤ N)
    (i : Fin ((fareySet N).card-1)) : ∃ v, unitFrac N v = fareyAt N i.val :=
  (unitFrac_range _).2 ((fareyAt_range_short hN _).1 ⟨i,rfl⟩)

private noncomputable def fareyCandidate {N : ℕ} (hN : 1 ≤ N)
    (i : Fin ((fareySet N).card-1)) := Classical.choose (fareyCandidate_exists hN i)

private noncomputable def fareyReindex {N : ℕ} (hN : 1 ≤ N) :
    Fin ((fareySet N).card-1) ≃ FareyIndices N := by
  let A (i : Fin ((fareySet N).card-1)) := fareyAt N i.val
  let f := fareyCandidate hN
  have hf (i : Fin ((fareySet N).card-1)) : unitFrac N (f i) = A i :=
    Classical.choose_spec (fareyCandidate_exists hN i)
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he := congrArg (unitFrac N) h
    rw [hf,hf] at he
    exact Fin.ext (fareyAt_inj_on (by have := i.isLt; omega) (by have := j.isLt; omega) he)
  · intro v
    obtain ⟨i,hi⟩ := (fareyAt_range_short hN _).2 ((unitFrac_range _).1 ⟨v,rfl⟩)
    exact ⟨i,unitFrac_inj N ((hf i).trans hi)⟩

private theorem fareyReindex_value {N : ℕ} (hN : 1 ≤ N) (i : Fin ((fareySet N).card-1)) :
    unitFrac N (fareyReindex hN i) = fareyAt N i.val := by
  change unitFrac N (fareyCandidate hN i) = _
  exact Classical.choose_spec (fareyCandidate_exists hN i)

#print axioms fareyReindex_value
end OMA.S_oeis_a000521

open scoped Interval
open Set MeasureTheory
namespace OMA.S_oeis_a000521

private theorem right_cut_formula {N i : ℕ} (hi : i+1 < (fareySet N).card) :
    fareyCut N (i+1) - (fareyAt N i:ℝ) =
      JFareyEdge.edgeWidth (fareyAt N i).den ((fareyAt N (i+1)).den:ℤ) := by
  let x := fareyAt N i
  let r := fareyAt N (i+1)
  have he : (x:ℝ) = (x.num:ℝ)/x.den := by exact_mod_cast (Rat.num_div_den x).symm
  have hd : (r.num:ℝ)*(x.den:ℝ) - (x.num:ℝ)*(r.den:ℝ) = 1 :=
    by exact_mod_cast (fareyAt_adjacent hi).1
  change ((x.num:ℝ)+(r.num:ℝ))/((x.den:ℝ)+(r.den:ℝ)) - (x:ℝ) = _
  rw [he]
  unfold JFareyEdge.edgeWidth
  push_cast
  change _ = 1/((x.den:ℝ)*((x.den:ℝ)+r.den))
  field_simp
  linarith

private theorem left_cut_formula {N i : ℕ} (hi : i+1 < (fareySet N).card) :
    ((fareyAt N (i+1)):ℝ) - fareyCut N (i+1) =
      JFareyEdge.edgeWidth (fareyAt N (i+1)).den ((fareyAt N i).den:ℤ) := by
  let x := fareyAt N i
  let r := fareyAt N (i+1)
  have he : (r:ℝ) = (r.num:ℝ)/r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hd : (r.num:ℝ)*(x.den:ℝ) - (x.num:ℝ)*(r.den:ℝ) = 1 :=
    by exact_mod_cast (fareyAt_adjacent hi).1
  change (r:ℝ) - ((x.num:ℝ)+(r.num:ℝ))/((x.den:ℝ)+(r.den:ℝ)) = _
  rw [he]
  unfold JFareyEdge.edgeWidth
  push_cast
  change _ = 1/((r.den:ℝ)*((r.den:ℝ)+x.den))
  calc
    _ = ((r.num:ℝ)*(x.den:ℝ) - (x.num:ℝ)*(r.den:ℝ)) /
        ((r.den:ℝ)*((r.den:ℝ)+x.den)) := by field_simp; ring
    _ = _ := by rw [hd]

private theorem fareyInv_correct {k : ℕ} [NeZero k] (u : (ZMod k)ˣ) :
    (fareyInvNum u:ZMod k)*u.val = -1 := by
  simp [fareyInvNum, neg_mul, Units.inv_mul]

private theorem fareyReindex_widths {N : ℕ} (hN : 1 ≤ N)
    (i : Fin ((fareySet N).card-1)) :
    let v := fareyReindex hN i
    let k := v.1.val+1
    let h' := fareyInvNum v.2
    let x := fareyAt N i.val
    (x:ℝ)-fareyCut N i.val =
      JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (-(h':ZMod k))) ∧
    fareyCut N (i.val+1)-(x:ℝ) =
      JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (h':ZMod k)) := by
  dsimp only
  let v := fareyReindex hN i
  let k := v.1.val+1
  let h' := fareyInvNum v.2
  let x := fareyAt N i.val
  have hk : NeZero k := ⟨by dsimp [k]; omega⟩
  let : NeZero k := hk
  have hi : i.val+1 < (fareySet N).card := by have := i.isLt; omega
  have hdata := unitFrac_data v
  rw [fareyReindex_value hN i] at hdata
  have hk' : x.den = k := hdata.2
  have hh : (x.num:ZMod k) = v.2.val := by rw [hdata.1]; simp
  have hh' : (h':ZMod k)*v.2.val = -1 := fareyInv_correct v.2
  change (x:ℝ)-fareyCut N i.val = JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (-(h':ZMod k))) ∧
    fareyCut N (i.val+1)-(x:ℝ) = JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (h':ZMod k))
  constructor
  · rcases i with ⟨i,hi0⟩
    cases i with
    | zero =>
      have hz : x = 0 := fareyAt_zero hN
      have hk1 : k = 1 := by rw [← hk',hz]; rfl
      have hres : ((N:ℤ):ZMod k) = -(h':ZMod k) := by
        have H (j : ℕ) (hj : j=1) (t : ℤ) : ((N:ℤ):ZMod j) = -(t:ZMod j) := by
          subst j
          exact Subsingleton.elim _ _
        exact H k hk1 h'
      rw [JFareyEdge.denLift_unique (N:ℤ) _ (N:ℤ) ⟨by omega,le_rfl⟩ hres,
        hz, fareyCut, JFareyEdge.edgeWidth, hk1]
      push_cast
      ring
    | succ i =>
      let y := fareyAt N i
      have hi' : i+1 < (fareySet N).card := by omega
      have H := fareyAt_adjacent hi'
      have hDet : (y.den:ℤ)*x.num = (k:ℤ)*y.num + 1 := by
        rw [← hk']
        have HA := H.1
        change x.num * (y.den:ℤ) - y.num * (x.den:ℤ) = 1 at HA
        linarith
      have hND := (mem_fareySet.1 (fareyAt_mem (N:=N) (i:=i) (by omega))).2.2
      change y.den ≤ N at hND
      have hw : (N:ℤ)+1-k ≤ (y.den:ℤ) ∧ (y.den:ℤ) ≤ N := by
        have hhN := H.2
        change N+1 ≤ y.den + x.den at hhN
        rw [hk'] at hhN
        omega
      have hres := farey_neighbor_residue_of_det true v.2 x.num h' y.den y.num hh hh' hDet
      change ((y.den:ℤ):ZMod k) = -(h':ZMod k) at hres
      rw [JFareyEdge.denLift_unique (N:ℤ) _ (y.den:ℤ) hw hres]
      have eq := left_cut_formula hi'
      change (x:ℝ)-fareyCut N (i+1) = JFareyEdge.edgeWidth x.den (y.den:ℤ) at eq
      simpa only [hk'] using eq
  · let r := fareyAt N (i.val+1)
    have H := fareyAt_adjacent hi
    have hDet : (r.den:ℤ)*x.num = (k:ℤ)*r.num - 1 := by
      rw [← hk']
      have HA := H.1
      change r.num*(x.den:ℤ)-x.num*(r.den:ℤ)=1 at HA
      linarith
    have hND := (mem_fareySet.1 (fareyAt_mem hi)).2.2
    change r.den ≤ N at hND
    have hw : (N:ℤ)+1-k ≤ (r.den:ℤ) ∧ (r.den:ℤ) ≤ N := by
      have hhN := H.2
      change N+1 ≤ x.den+r.den at hhN
      rw [hk'] at hhN
      omega
    have hres := farey_neighbor_residue_of_det false v.2 x.num h' r.den r.num hh hh' (by simpa only [Bool.false_eq_true, if_false, sub_eq_add_neg] using hDet)
    change ((r.den:ℤ):ZMod k) = (h':ZMod k) at hres
    rw [JFareyEdge.denLift_unique (N:ℤ) _ (r.den:ℤ) hw hres]
    have eq := right_cut_formula hi
    change fareyCut N (i.val+1)-(x:ℝ) = JFareyEdge.edgeWidth x.den (r.den:ℤ) at eq
    rw [hk'] at eq
    exact eq

#print axioms fareyReindex_widths
end OMA.S_oeis_a000521


open scoped Interval MatrixGroups
open Set MeasureTheory UpperHalfPlane
namespace OMA.S_oeis_a000521

private theorem absCoeff_regularPhase_kernel_bound {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (h h' : ℤ) (n m : ℕ) {u : ℝ} (hu : |u| ≤ 1/((k:ℝ)*(N:ℝ))) :
    ‖(a m:ℂ)*(regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)‖ ≤
      Real.exp (2*Real.pi*(n:ℝ))*(‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m) := by
  have H : ‖regularPhase h (k:ℤ) h' m n‖ = 1 := by
    unfold regularPhase
    rw [Complex.norm_exp]
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, norm_mul, H, one_mul]
  calc
    _ ≤ ‖(a m:ℂ)‖*(Real.exp (2*Real.pi*(n:ℝ))*(Real.exp (-Real.pi))^m) :=
      mul_le_mul_of_nonneg_left (edgeKernel_norm hk hkN u hu) (norm_nonneg _)
    _ = _ := by ring

private theorem centered_regular_series_integrable {N k n : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (h h' : ℤ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLu : L ≤ 1/((k:ℝ)*(N:ℝ))) (hRu : R ≤ 1/((k:ℝ)*(N:ℝ))) :
    (∫ u in -L..R, ∑' m : ℕ, (a m:ℂ)*(regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) =
    ∑' m : ℕ, (a m:ℂ)*(∫ u in -L..R, regularPhase h (k:ℤ) h' m n*coreKernel N k n m u) := by
  let M (m : ℕ) := Real.exp (2*Real.pi*(n:ℝ))*(‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m)
  have HM : Summable M := abs_coeff_exp_summable.mul_left _
  have E := integral_tsum_of_uniform_summable_bound (A:= -L) (B:=R) (by linarith)
    (F:=fun m u => (a m:ℂ)*(regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) HM
    (fun m => (((coreKernel_continuous N k n m hk (hk.trans_le hkN)).const_mul _).const_mul _).continuousOn)
    (fun m u hu => absCoeff_regularPhase_kernel_bound hk hkN h h' n m
      (abs_le.mpr ⟨by linarith [hu.1],hu.2.trans hRu⟩))
  simpa only [intervalIntegral.integral_const_mul] using E

private theorem centered_regular_coeff_summable {N k n : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (h h' : ℤ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLu : L ≤ 1/((k:ℝ)*(N:ℝ))) (hRu : R ≤ 1/((k:ℝ)*(N:ℝ))) :
    Summable (fun m : ℕ => (a m:ℂ)*(∫ u in -L..R,
      regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) := by
  let M (m : ℕ) := Real.exp (2*Real.pi*(n:ℝ))*(‖(a m:ℂ)‖*(Real.exp (-Real.pi))^m)
  have HM : Summable M := abs_coeff_exp_summable.mul_left _
  apply Summable.of_norm
  refine (HM.mul_right |R-(-L)|).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro m
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C:=M m) (fun u hu => by
    rw [Set.uIoc_of_le (by linarith)] at hu
    exact absCoeff_regularPhase_kernel_bound hk hkN h h' n m (abs_le.mpr ⟨by linarith [hu.1],hu.2.trans hRu⟩))

private theorem centered_arc_decomp {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (h h' : ℤ)
    (hd : (k:ℤ) ∣ h'*h+1) (n : ℕ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLu : L ≤ 1/((k:ℝ)*(N:ℝ))) (hRu : R ≤ 1/((k:ℝ)*(N:ℝ))) :
    (∫ u in -L..R, aHorizontalIntegrand n (coreY N) (u+(h:ℝ)/(k:ℝ))) =
      (∫ u in -L..R, fareyPhase h (k:ℤ) h' n*poleKernel N k n u) +
      (∑' m : ℕ, (a m:ℂ)*(∫ u in -L..R, regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) := by
  obtain ⟨l,hl⟩ := hd
  have hK : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hN := hk.trans_le hkN
  have hy : 0 < coreY N := by unfold coreY; positivity
  let τ (u : ℝ) := horTau (coreY N) hy (u+(h:ℝ)/(k:ℝ))
  let P (u : ℝ) := fareyPhase h (k:ℤ) h' n*poleKernel N k n u
  let T (u : ℝ) := jReg (fareyMatrix h (k:ℤ) h' l hl • τ u) *
    Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ u:ℂ))
  have w (u : ℝ) : (τ u:ℂ)-(h:ℂ)/(k:ℂ) = (u:ℂ)+(coreY N:ℂ)*Complex.I := by
    change (((u+(h:ℝ)/(k:ℝ):ℝ):ℂ)+(coreY N:ℂ)*Complex.I)-(h:ℂ)/(k:ℂ) = _
    push_cast
    ring
  have H (u : ℝ) : aHorizontalIntegrand n (coreY N) (u+(h:ℝ)/(k:ℝ)) = P u+T u := by
    rw [aHorizontalIntegrand_eq n hy]
    change jUpper (τ u)*Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(n:ℂ)*(τ u:ℂ)) = _
    have W := farey_integrand_split h (k:ℤ) h' l hl hK (τ u) n
    dsimp only at W
    simp only [Int.cast_natCast, w] at W
    exact W
  have HT (u : ℝ) :
    (∑' m : ℕ, (a m:ℂ)*(regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) = T u := by
    have H := (farey_regular_hasSum h (k:ℤ) h' l hl hK (τ u) n).tsum_eq
    simp only [Int.cast_natCast, w] at H
    exact H
  have hP : Continuous P := (poleKernel_continuous N k n hk hN).const_mul _
  have hT : Continuous T := by
    have he (u : ℝ) : T u = aHorizontalIntegrand n (coreY N) (u+(h:ℝ)/(k:ℝ))-P u := by rw [H]; ring
    rw [show T = (fun u : ℝ => aHorizontalIntegrand n (coreY N) (u+(h:ℝ)/(k:ℝ))-P u) from funext he]
    exact ((aHorizontalIntegrand_continuous n hy).comp (by fun_prop)).sub hP
  simp_rw [H]
  rw [intervalIntegral.integral_add (hP.intervalIntegrable _ _) (hT.intervalIntegrable _ _)]
  rw [← centered_regular_series_integrable hk hkN h h' hL hR hLu hRu]
  rw [show (fun u => ∑' m : ℕ, (a m:ℂ)*(regularPhase h (k:ℤ) h' m n*coreKernel N k n m u)) = T from funext HT]
end OMA.S_oeis_a000521


open scoped Interval
namespace OMA.S_oeis_a000521

theorem poleAlignedAt_eq_J (N k n : ℕ) [NeZero k] :
    poleAlignedAt N k n =
      JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k) * JPoleContour.J k N n := by
  unfold poleAlignedAt JPoleContour.J poleOuterWidth
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  unfold poleKernel JPoleContour.kernel JPoleContour.s JPoleContour.w coreY
  dsimp only
  push_cast
  congr 1
  rw [← div_div]
  ring

#print axioms poleAlignedAt_eq_J
end OMA.S_oeis_a000521


open scoped Interval MatrixGroups BigOperators
open Set MeasureTheory UpperHalfPlane Filter
namespace OMA.S_oeis_a000521

private noncomputable def Lwidth (N : ℕ) {k : ℕ} (u : (ZMod k)ˣ) : ℝ :=
  JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (-(fareyInvNum u:ZMod k)))

private noncomputable def Rwidth (N : ℕ) {k : ℕ} (u : (ZMod k)ˣ) : ℝ :=
  JFareyEdge.edgeWidth k (JFareyEdge.denLift (N:ℤ) (fareyInvNum u:ZMod k))

private noncomputable def canonicalArc (N n : ℕ) {k : ℕ} (u : (ZMod k)ˣ) : ℂ :=
  ∫ w in -(Lwidth N u)..Rwidth N u,
    aHorizontalIntegrand n (coreY N) (w+(fareyNum u:ℝ)/(k:ℝ))

private theorem canonicalArc_decomp {N k : ℕ} [NeZero k] (hkN : k ≤ N)
    (n : ℕ) (u : (ZMod k)ˣ) :
    canonicalArc N n u =
      (∫ w in -(Lwidth N u)..Rwidth N u, fareyPhase (fareyNum u) (k:ℤ) (fareyInvNum u) n *
        poleKernel N k n w) +
      (∑' m : ℕ, (a m:ℂ)*(∫ w in -(Lwidth N u)..Rwidth N u,
        regularPhase (fareyNum u) (k:ℤ) (fareyInvNum u) m n*coreKernel N k n m w)) := by
  have H := fareyInv_correct u
  have hnum : (fareyNum u:ZMod k) = u.val := by simp [fareyNum]
  have hK := NeZero.pos k
  have hd : (k:ℤ) ∣ fareyInvNum u * fareyNum u + 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [hnum,H,neg_add_cancel]
  have hl := JFareyEdge.edgeWidth_mem hkN (-(fareyInvNum u : ZMod k))
  have hr := JFareyEdge.edgeWidth_mem hkN (fareyInvNum u : ZMod k)
  have hz : 0 ≤ JFareyEdge.edgeWidth k (N:ℤ) := by unfold JFareyEdge.edgeWidth; positivity
  exact centered_arc_decomp hK hkN _ _ hd n (hz.trans hl.1) (hz.trans hr.1)
    (hl.2.trans (upper_edge_le hkN)) (hr.2.trans (upper_edge_le hkN))

private theorem sum_canonicalArc {N k n : ℕ} [NeZero k] (hkN : k ≤ N) :
    (∑ u : (ZMod k)ˣ, canonicalArc N n u) = poleAt N k n + regularUnsplitAt N k n := by
  classical
  simp_rw [canonicalArc_decomp hkN n]
  rw [Finset.sum_add_distrib]
  congr 1
  · symm
    exact poleAt_eq_farey n fareyNum fareyInvNum
      (fun u => JFareyEdge.denLift (N:ℤ) (-(fareyInvNum u:ZMod k)))
      (fun u => JFareyEdge.denLift (N:ℤ) (fareyInvNum u:ZMod k))
      (fun u => by simp [fareyNum]) fareyInv_correct
      (fun _ => JFareyEdge.denLift_mem _ _) (fun _ => JFareyEdge.denLift_mem _ _)
      (fun _ => JFareyEdge.denLift_cast _ _) (fun _ => JFareyEdge.denLift_cast _ _)
  · let F (u : (ZMod k)ˣ) (m : ℕ) := (a m:ℂ)*(∫ w in -(Lwidth N u)..Rwidth N u,
      regularPhase (fareyNum u) (k:ℤ) (fareyInvNum u) m n*coreKernel N k n m w)
    have hF (u : (ZMod k)ˣ) : Summable (F u) := by
      have hl := JFareyEdge.edgeWidth_mem hkN (-(fareyInvNum u : ZMod k))
      have hr := JFareyEdge.edgeWidth_mem hkN (fareyInvNum u : ZMod k)
      have hz : 0 ≤ JFareyEdge.edgeWidth k (N:ℤ) := by unfold JFareyEdge.edgeWidth; positivity
      exact centered_regular_coeff_summable (NeZero.pos k) hkN _ _
        (hz.trans hl.1) (hz.trans hr.1) (hl.2.trans (upper_edge_le hkN)) (hr.2.trans (upper_edge_le hkN))
    change (∑ u, ∑' m, F u m) = _
    rw [← Summable.tsum_finsetSum (fun u _ => hF u)]
    unfold regularUnsplitAt
    congr 1
    funext m
    exact (Finset.mul_sum _ _ _).symm

private theorem fareyArc_eq_canonical {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (i : Fin ((fareySet N).card-1)) :
    (∫ x in fareyCut N i.val..fareyCut N (i.val+1), aHorizontalIntegrand n (coreY N) x) =
      let v := fareyReindex hN i
      canonicalArc N n v.2 := by
  dsimp only
  let v := fareyReindex hN i
  let x := fareyAt N i.val
  let k := v.1.val+1
  have hd := unitFrac_data v
  rw [fareyReindex_value hN i] at hd
  have H : (x:ℝ) = (fareyNum v.2:ℝ)/(k:ℝ) := by
    have H0 : (x:ℝ) = (x.num:ℝ)/x.den := by exact_mod_cast (Rat.num_div_den x).symm
    change x.num = (v.2.val.val:ℤ) ∧ x.den = k at hd
    rw [H0,hd.1,hd.2]
    rfl
  change _ = ∫ w in -(Lwidth N v.2)..Rwidth N v.2,
    aHorizontalIntegrand n (coreY N) (w+(fareyNum v.2:ℝ)/(k:ℝ))
  rw [← H, intervalIntegral.integral_comp_add_right]
  obtain ⟨hl,hr⟩ := fareyReindex_widths hN i
  have hl' : Lwidth N v.2 = (x:ℝ)-fareyCut N i.val := hl.symm
  have hr' : Rwidth N v.2 = fareyCut N (i.val+1)-(x:ℝ) := hr.symm
  rw [hl',hr',sub_add_cancel]
  congr 1
  ring

private noncomputable def completeWeight (n k : ℕ) : ℂ :=
  if hk : k=0 then 0 else let : NeZero k := ⟨hk⟩
    JKloosterman.kloosterman (-1:ZMod k) (n:ZMod k)

private theorem completeWeight_bound (n k : ℕ) (hk : 0 < k) :
    ‖completeWeight n k‖ ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) := by
  let : NeZero k := ⟨hk.ne'⟩
  rw [completeWeight, dif_neg hk.ne']
  exact JKloosterman.kloosterman_bound k (-1:(ZMod k)ˣ) _

theorem finite_farey_identity {N n : ℕ} (hN : 1 ≤ N) :
    (a n:ℂ) = JPoleContour.alignedSum (completeWeight n) n N +
      poleDifference N n + regularUnsplitTotal N n := by
  classical
  have hN0 : 0 < N := by omega
  have hy : 0 < coreY N := by unfold coreY; positivity
  have E := a_farey_integral_partition n hy hN
  rw [← Fin.sum_univ_eq_sum_range] at E
  have H : (a n:ℂ) = ∑ v : FareyIndices N, canonicalArc N n v.2 := by
    calc
      _ = ∑ i : Fin ((fareySet N).card-1), canonicalArc N n (fareyReindex hN i).2 := by
        rw [E]
        exact Finset.sum_congr rfl fun i _ => fareyArc_eq_canonical hN n i
      _ = _ := Equiv.sum_comp (fareyReindex hN) (fun v => canonicalArc N n v.2)
  rw [Fintype.sum_sigma] at H
  simp_rw [fun i : Fin N => sum_canonicalArc (N:=N) (k:=i.val+1) (n:=n) (by have := i.isLt; omega)] at H
  rw [H]
  unfold JPoleContour.alignedSum poleDifference regularUnsplitTotal
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => let : NeZero (i+1) := ⟨by omega⟩; poleAt N (i+1) n+regularUnsplitAt N (i+1) n) N]
  apply Finset.sum_congr rfl
  intro i hi
  let : NeZero (i+1) := ⟨by omega⟩
  have HJ : poleAlignedAt N (i+1) n = completeWeight n (i+1)*JPoleContour.J (i+1) N n := by
    rw [completeWeight, dif_neg (by omega : i+1 ≠ 0)]
    exact poleAlignedAt_eq_J N _ n
  change poleAt N (i+1) n+regularUnsplitAt N (i+1) n =
    completeWeight n (i+1)*JPoleContour.J (i+1) N n + (poleAt N (i+1) n-poleAlignedAt N (i+1) n) +
      regularUnsplitAt N (i+1) n
  rw [HJ]
  ring

#print axioms finite_farey_identity
end OMA.S_oeis_a000521


open scoped BigOperators Topology
open Filter MeasureTheory
namespace OMA.S_oeis_a000521

private noncomputable def besselTerm (n j : ℕ) : ℝ :=
  2*Real.pi/(Real.sqrt (n:ℝ)*((j+1:ℕ):ℝ)) *
    JBessel.poissonI₁ (4*Real.pi*Real.sqrt (n:ℝ)/((j+1:ℕ):ℝ))

theorem a_rademacher_complex {n : ℕ} (hn : 0 < n) :
    (a n:ℂ) = ∑' j : ℕ, completeWeight n (j+1)*(besselTerm n j:ℂ) := by
  have hc : Tendsto (fun N => JPoleContour.alignedSum (completeWeight n) n N +
      poleDifference N n + regularUnsplitTotal N n) atTop (nhds (a n:ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact finite_farey_identity hN
  have hL := JPoleContour.alignedSum_limit_from_divisor (completeWeight n) n hn (completeWeight_bound n)
  have hc' := (hL.add (poleDifference_tendsto_zero n hn)).add (regularUnsplitTotal_tendsto_zero n hn)
  exact tendsto_nhds_unique hc (by simpa only [add_zero, besselTerm] using hc')

private theorem completeWeight_summable (n : ℕ) :
    Summable (fun j : ℕ => ‖completeWeight n (j+1)‖/((j+1:ℕ):ℝ)^2) := by
  have H := JDivisor.weighted_budget (A := fun k => ‖completeWeight n k‖) (by
    intro k hk
    simpa only [abs_of_nonneg (norm_nonneg _)] using completeWeight_bound n k (by omega))
  apply (summable_nat_add_iff 1).1
  simpa only [abs_of_nonneg (norm_nonneg _), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
    show (1:ℝ)+1=2 by norm_num, show (1:ℕ)+1=2 by decide] using H.1

theorem a_rademacher_real {n : ℕ} (hn : 0 < n) :
    (a n:ℝ) = ∑' j : ℕ, JKloosterman.rademacherKloosterman n (j+1)*besselTerm n j := by
  let K := 2*Real.pi*Real.exp (2*Real.pi+4*Real.pi^2*(n:ℝ))*(5*Real.pi)
  have hB (j : ℕ) : ‖(besselTerm n j:ℂ)‖ ≤ K/((j+1:ℕ):ℝ)^2 := by
    have H := JPoleContour.J_tendsto_vertical (k:=j+1) (n:=n) (by omega)
    rw [JPoleContour.verticalValue_eq_bessel (by omega) hn] at H
    refine le_of_tendsto (tendsto_norm.comp H) ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    exact JPoleContour.J_majorant (by omega) (by omega)
  have hs : Summable (fun j : ℕ => completeWeight n (j+1)*(besselTerm n j:ℂ)) := by
    apply Summable.of_norm
    refine ((completeWeight_summable n).mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro j
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)).trans_eq (by ring)
  have H := congrArg Complex.re (a_rademacher_complex hn)
  rw [Complex.re_tsum hs] at H
  have H' (j : ℕ) : (completeWeight n (j+1)*(besselTerm n j:ℂ)).re =
      JKloosterman.rademacherKloosterman n (j+1)*besselTerm n j := by
    rw [completeWeight, JKloosterman.rademacherKloosterman, dif_neg (by omega), dif_neg (by omega)]
    simp [Complex.mul_re]
  simpa only [Complex.intCast_re, H'] using H

#print axioms a_rademacher_complex
#print axioms a_rademacher_real
end OMA.S_oeis_a000521

namespace VerifiedBounds

namespace JTruncations
open Polynomial

noncomputable def trunc (a : ℕ → ℚ) (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (a i)

theorem trunc_succ (a : ℕ → ℚ) (n : ℕ) :
    trunc a (n+1) = trunc a n + monomial (n+1) (a (n+1)) := by
  simp only [trunc, Finset.sum_range_succ (n := n+1)]

theorem coeff_trunc (a : ℕ → ℚ) (n m : ℕ) :
    (trunc a n).coeff m = if m ≤ n then a m else 0 := by
  classical
  by_cases hm : m ≤ n
  · rw [if_pos hm]
    unfold trunc
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro b _ h
      simp [coeff_monomial, h]
    · intro hh
      exact False.elim (hh (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hm]
    unfold trunc
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro b hb
    have := Finset.mem_range.mp hb
    have hne : b ≠ m := by omega
    simp [coeff_monomial, hne]

theorem coeff_shift (p : ℚ[X]) (k m : ℕ) (r : ℚ) :
    (monomial k r * p).coeff m = if k ≤ m then r * p.coeff (m-k) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

theorem trunc_logConcave (a : ℕ → ℚ) (hp : ∀ i, 0 < a i)
    (hl : ∀ i, a i * a (i+2) ≤ a (i+1) ^ 2) (n m : ℕ) :
    0 ≤ ((trunc a (n+1))^2 - trunc a n * trunc a (n+2)).coeff m := by
  have hr : Antitone (fun i => a (i+1) / a i) := by
    apply antitone_nat_of_succ_le
    intro i
    apply (div_le_div_iff₀ (hp (i+1)) (hp i)).2
    simpa [pow_two, mul_comm, Nat.add_assoc] using hl i
  have he : (trunc a (n+1))^2 - trunc a n * trunc a (n+2) =
      monomial (n+1) (a (n+1)) * trunc a (n+1) -
      monomial (n+2) (a (n+2)) * trunc a n := by
    rw [trunc_succ a (n+1), trunc_succ a n]
    ring
  rw [he, coeff_sub, coeff_shift, coeff_shift, coeff_trunc, coeff_trunc]
  by_cases h₁ : n+1 ≤ m
  · rw [if_pos h₁]
    by_cases h₂ : n+2 ≤ m
    · rw [if_pos h₂]
      by_cases h₃ : m-(n+2) ≤ n
      · have h₄ : m-(n+1) ≤ n+1 := by omega
        rw [if_pos h₃, if_pos h₄]
        apply sub_nonneg.mpr
        have hratio := hr (show m-(n+2) ≤ n+1 by omega)
        have hx := (div_le_div_iff₀ (hp (n+1)) (hp (m-(n+2)))).mp hratio
        have hi : m-(n+2)+1 = m-(n+1) := by omega
        rw [hi, mul_comm (a (m-(n+1)))] at hx
        exact hx
      · have h₄ : ¬ m-(n+1) ≤ n+1 := by omega
        rw [if_neg h₃, if_neg h₄]
        simp
    · have h₃ : m-(n+1) = 0 := by omega
      rw [if_neg h₂, h₃, if_pos (Nat.zero_le _), sub_zero]
      exact mul_nonneg (hp _).le (hp _).le
  · have h₂ : ¬ n+2 ≤ m := by omega
    rw [if_neg h₁, if_neg h₂, sub_zero]

def withPole (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => a i

theorem trunc_withPole_logConcave (a : ℕ → ℚ) (hp : ∀ i, 0 < a i)
    (hl : ∀ i, a i * a (i+2) ≤ a (i+1) ^ 2)
    (h0 : a 0 = 744) (h1 : a 1 = 196884) (n m : ℕ) :
    0 ≤ ((trunc (withPole a) (n+2))^2 -
      trunc (withPole a) (n+1) * trunc (withPole a) (n+3)).coeff m := by
  apply trunc_logConcave (withPole a) _ _ (n+1) m
  · intro i
    cases i with
    | zero => norm_num [withPole]
    | succ i => exact hp i
  · intro i
    cases i with
    | zero => norm_num [withPole, h0, h1]
    | succ i => exact hl i

#print axioms trunc_logConcave
#print axioms trunc_withPole_logConcave
end JTruncations

/-!
# OEIS A000521: coefficients of the modular invariant j

Source: https://oeis.org/A000521
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` (`n ≥ -1`) is the coefficient of `q^n` in `j(τ) = 1/q + 744 + 196884 q + ⋯`,
`q = e^(2πiτ)`. Conjecture (OEIS entry): `a(n)` for `n ≥ 0` is never a perfect power, and
`(a(n+1)/a(n))_{n ≥ 0}` is strictly decreasing.

Conventions:
* `j = E₄³ / Δ` with `E₄ = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ` and `Δ = q ∏_{k ≥ 1} (1 - q^k)^24`. So
  `q j = E₄³ · D⁻¹` in `ℤ⟦q⟧` with `D = ∏_{k ≥ 1} (1 - q^k)^24`, which has constant term `1`;
  the coefficient of `qⁿ` in `D` only involves the factors with `k ≤ n`. Then `a(n)` is the
  coefficient of `q^(n+1)` in `q j`; below `a n` is indexed by `n : ℕ` meaning `n ≥ 0`.
* A perfect power is `m ^ k` with `m : ℤ` and `k ≥ 2`.
-/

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

private theorem coeff_two_mul_int (f g : PowerSeries ℤ) :
    coeff 2 (f*g) = constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * constantCoeff g := by
  have hh : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
  rw [coeff_mul, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply]
  ring

private theorem coeff_two_pow_int (f : PowerSeries ℤ) (hf : constantCoeff f = 1) (n : ℕ) :
    2 * coeff 2 (f^n) = 2 * (n : ℤ) * coeff 2 f +
      (n : ℤ) * ((n : ℤ)-1) * (coeff 1 f)^2 := by
  induction n with
  | zero => norm_num [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_two_mul_int, coeff_one_pow]
    simp only [map_pow, hf, one_pow, mul_one, one_mul, Nat.cast_succ]
    linear_combination ih

private lemma D1 : coeff 1 D = -24 := by
  unfold D
  rw [coeff_mk]
  norm_num [Finset.prod_range_succ, coeff_one_pow, map_sub, coeff_one, coeff_one_X]

private lemma D2 : coeff 2 D = 252 := by
  have hP : (∏ k ∈ Finset.range 2, (1-X^(k+1) : PowerSeries ℤ)^24) =
      (1-X : PowerSeries ℤ)^24 * (1-X^2 : PowerSeries ℤ)^24 := by
    simp [Finset.prod_range_succ]
  unfold D
  rw [coeff_mk, hP, coeff_two_mul_int]
  have hX1 : coeff 1 (1-X : PowerSeries ℤ) = -1 := by norm_num [coeff_one]
  have hX2 : coeff 2 (1-X : PowerSeries ℤ) = 0 := by norm_num [coeff_one, coeff_X]
  have hY1 : coeff 1 (1-X^2 : PowerSeries ℤ) = 0 := by norm_num [coeff_one, coeff_X_pow]
  have hY2 : coeff 2 (1-X^2 : PowerSeries ℤ) = -1 := by norm_num [coeff_one, coeff_X_pow]
  have hx : constantCoeff (1-X : PowerSeries ℤ) = 1 := by simp
  have hy : constantCoeff (1-X^2 : PowerSeries ℤ) = 1 := by simp
  have hx2 := coeff_two_pow_int _ hx 24
  have hy2 := coeff_two_pow_int _ hy 24
  norm_num [hX1, hX2, hY1, hY2] at hx2 hy2
  simp only [map_pow, hx, hy, one_pow, one_mul, mul_one, coeff_one_pow, hX1, hY1,
    mul_zero, add_zero]
  linarith

private lemma I0 : constantCoeff (invOfUnit D 1) = 1 := by simp

private lemma I1 : coeff 1 (invOfUnit D 1) = 24 := by
  have hh : Finset.antidiagonal 1 = {(0,1),(1,0)} := rfl
  rw [coeff_invOfUnit, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, I0, D1]

private lemma I2 : coeff 2 (invOfUnit D 1) = 324 := by
  have hh : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
  rw [coeff_invOfUnit, hh]
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, I0, I1, D1, D2]

private lemma E0 : constantCoeff E4 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, E4, coeff_mk]
  simp

private lemma E1 : coeff 1 E4 = 240 := by
  rw [E4, coeff_mk]
  norm_num [ArithmeticFunction.sigma_one]

private lemma E2 : coeff 2 E4 = 2160 := by
  have hsig : ArithmeticFunction.sigma 3 2 = 9 := by decide +kernel
  rw [E4, coeff_mk]
  norm_num [hsig]

theorem a_zero_exact : a 0 = 744 := by
  unfold a qj
  change coeff 1 (E4^3 * invOfUnit D 1) = _
  rw [coeff_one_mul, coeff_one_pow]
  norm_num [E0, E1, I0, I1]

theorem a_one_exact : a 1 = 196884 := by
  unfold a qj
  change coeff 2 (E4^3 * invOfUnit D 1) = _
  rw [coeff_two_mul_int, coeff_one_pow]
  have hh := coeff_two_pow_int E4 E0 3
  norm_num [E0, E1, E2, I0, I1, I2] at hh ⊢
  linarith

theorem sun_polynomial (hp : ∀ i, 0 < (a i : ℚ))
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc fun i => (a i : ℚ)
    0 ≤ ((T (n+1))^2 - T n * T (n+2)).coeff m :=
  JTruncations.trunc_logConcave _ hp hl n m

theorem sun_shifted_laurent (hp : ∀ i, 0 < (a i : ℚ))
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc (JTruncations.withPole fun i => (a i : ℚ))
    0 ≤ ((T (n+2))^2 - T (n+1) * T (n+3)).coeff m := by
  apply JTruncations.trunc_withPole_logConcave _ hp hl
  · norm_num [a_zero_exact]
  · norm_num [a_one_exact]

#print axioms sun_polynomial
#print axioms sun_shifted_laurent
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521
open PowerSeries
local notation "PS" => PowerSeries ℤ

private def Agree (N : ℕ) (f g : PS) : Prop :=
  ∀ m ≤ N, coeff m f = coeff m g

private theorem agree_mul {N : ℕ} {a b c d : PS}
    (h₁ : Agree N a b) (h₂ : Agree N c d) : Agree N (a*c) (b*d) := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_antidiagonal.mp hi
  rw [h₁ _ (by omega), h₂ _ (by omega)]

private theorem agree_pow {N : ℕ} {a b : PS} (h : Agree N a b) (k : ℕ) :
    Agree N (a^k) (b^k) := by
  induction k with
  | zero => intro m _; rfl
  | succ k ih => simpa only [pow_succ] using agree_mul ih h

private noncomputable def fac (i : ℕ) : PS := 1 - X^(i+1)

private theorem cFac (i : ℕ) : constantCoeff (fac i) = 1 := by
  simp [fac]

private theorem den_agree (N i : ℕ) (hi : N ≤ i) :
    Agree N (∏ k ∈ Finset.range i, fac k ^ 24)
            (∏ k ∈ Finset.range N, fac k ^ 24) := by
  induction i, hi using Nat.le_induction with
  | base => intro m _; rfl
  | succ i hi ih =>
    rw [Finset.prod_range_succ, ← mul_one (∏ k ∈ Finset.range N, fac k ^ 24)]
    apply agree_mul ih
    simpa only [one_pow] using agree_pow (N:=N) (a:=fac i) (b:=1)
      (by
        intro m hm
        show coeff m (1 - X^(i+1) : PS) = coeff m 1
        rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero]) 24

private theorem def_den_agree (N : ℕ) :
    Agree N D (∏ k ∈ Finset.range N, fac k ^ 24) := by
  intro m hm
  rw [D, coeff_mk]
  exact (den_agree m N hm m le_rfl).symm

private theorem ccD_pos : constantCoeff D = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, D, coeff_mk]
  simp

private noncomputable def geom (i : ℕ) : PS :=
  PowerSeries.mk fun m => if (i+1) ∣ m then 1 else 0

private theorem geom_nonneg (i m : ℕ) : 0 ≤ coeff m (geom i) := by
  rw [geom, coeff_mk]
  split_ifs <;> norm_num

private theorem geom_inverse (i : ℕ) : fac i * geom i = 1 := by
  ext m
  rw [fac, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  by_cases h : i+1 ≤ m
  · have hm : m ≠ 0 := by omega
    rw [if_pos h, if_neg hm, geom, coeff_mk, coeff_mk]
    have hd : (i+1 ∣ m-(i+1)) ↔ (i+1 ∣ m) := by
      exact Nat.dvd_sub_iff_left h (dvd_refl _)
    simp [hd]
  · rw [if_neg h, sub_zero, geom, coeff_mk]
    by_cases hm : m = 0
    · simp [hm]
    · have hnd : ¬ i+1 ∣ m := by
        intro hd
        exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
      rw [if_neg hm, if_neg hnd]

private theorem series_prod_inverse (N : ℕ) :
    (∏ k ∈ Finset.range N, fac k ^ 24) *
      (∏ k ∈ Finset.range N, geom k ^ 24) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp only [← mul_pow, geom_inverse, one_pow, Finset.prod_const_one]

private theorem inv_agree (N : ℕ) :
    Agree N (invOfUnit D 1) (∏ k ∈ Finset.range N, geom k ^ 24) := by
  let G := ∏ k ∈ Finset.range N, geom k ^ 24
  let I := invOfUnit D 1
  have h := agree_mul (def_den_agree N) (show Agree N G G from fun _ _ => rfl)
  change Agree N (D * G) ((∏ k ∈ Finset.range N, fac k ^ 24) * G) at h
  rw [show (∏ k ∈ Finset.range N, fac k ^ 24) * G = 1 from series_prod_inverse N] at h
  have h2 := agree_mul (show Agree N I I from fun _ _ => rfl) h
  have h3 : I * D = 1 := invOfUnit_mul _ _ (by simpa using ccD_pos)
  rw [← mul_assoc, h3, one_mul, mul_one] at h2
  exact fun m hm => (h2 m hm).symm

private theorem nonneg_mul {f g : PS} (hf : ∀ m, 0 ≤ coeff m f)
    (hg : ∀ m, 0 ≤ coeff m g) (m : ℕ) : 0 ≤ coeff m (f*g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

private theorem nonneg_pow {f : PS} (hf : ∀ m, 0 ≤ coeff m f) (n m : ℕ) :
    0 ≤ coeff m (f^n) := by
  induction n generalizing m with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact nonneg_mul ih hf m

private theorem geom_prod_nonneg (N m : ℕ) :
    0 ≤ coeff m (∏ k ∈ Finset.range N, geom k ^ 24) := by
  induction N generalizing m with
  | zero => rw [Finset.prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact nonneg_mul ih (nonneg_pow (geom_nonneg N) 24) m

private theorem invD_nonneg (m : ℕ) : 0 ≤ coeff m (invOfUnit D 1) := by
  rw [inv_agree m m le_rfl]
  exact geom_prod_nonneg m m

private theorem E4_positive (m : ℕ) : 0 < coeff m E4 := by
  rw [E4, coeff_mk]
  split_ifs with hm
  · norm_num
  · have h := ArithmeticFunction.sigma_pos 3 m hm
    exact mul_pos (by norm_num) (by exact_mod_cast h)

private theorem pos_mul_of_const {f g : PS} (hf : ∀ m, 0 < coeff m f)
    (hg : ∀ m, 0 ≤ coeff m g) (h0 : 0 < constantCoeff g) (m : ℕ) :
    0 < coeff m (f*g) := by
  rw [coeff_mul]
  have hmem : (m,0) ∈ Finset.antidiagonal m := by simp
  have hlo := Finset.single_le_sum (f:=fun x : ℕ × ℕ => coeff x.1 f * coeff x.2 g)
    (fun x _ => mul_nonneg (hf _).le (hg _)) hmem
  have hterm : 0 < coeff m f * coeff 0 g :=
    mul_pos (hf _) (by rwa [coeff_zero_eq_constantCoeff_apply])
  exact hterm.trans_le hlo

theorem a_positive (n : ℕ) : 0 < a n := by
  have hSq : ∀ m, 0 < coeff m (E4^2) := by
    intro m
    rw [pow_two]
    exact pos_mul_of_const E4_positive (fun k => (E4_positive k).le)
      (by rw [E0]; norm_num) m
  have hCube : ∀ m, 0 < coeff m (E4^3) := by
    intro m
    rw [show (3:ℕ) = 2+1 by decide, pow_succ]
    exact pos_mul_of_const hSq (fun k => (E4_positive k).le)
      (by rw [E0]; norm_num) m
  exact pos_mul_of_const hCube invD_nonneg (by rw [I0]; norm_num) (n+1)

theorem sun_polynomial_from_logConcavity
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc fun i => (a i : ℚ)
    0 ≤ ((T (n+1))^2 - T n * T (n+2)).coeff m :=
  sun_polynomial (fun i => by exact_mod_cast a_positive i) hl n m

theorem sun_shifted_laurent_from_logConcavity
    (hl : ∀ i, (a i : ℚ) * a (i+2) ≤ (a (i+1) : ℚ)^2) (n m : ℕ) :
    let T := JTruncations.trunc (JTruncations.withPole fun i => (a i : ℚ))
    0 ≤ ((T (n+2))^2 - T (n+1) * T (n+3)).coeff m :=
  sun_shifted_laurent (fun i => by exact_mod_cast a_positive i) hl n m

#print axioms a_positive
#print axioms sun_polynomial_from_logConcavity
#print axioms sun_shifted_laurent_from_logConcavity
end OMA.S_oeis_a000521


open MeasureTheory Set

namespace JBessel

noncomputable def bPoly (u : ℝ) : ℝ := 1 - u/2 - u^2/8
noncomputable def clipped (u : ℝ) : ℝ := Real.sqrt (max 0 (1-u))

theorem clipped_error {u : ℝ} (hu : 0 ≤ u) :
    |clipped u - bPoly u| ≤ 3/8*u^3 := by
  rcases le_or_gt u 1 with h | h
  · have hs : (clipped u)^2 = 1-u := by
      unfold clipped
      rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    have hr : 0 ≤ clipped u := Real.sqrt_nonneg _
    have hu₂ : u^2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
    have hp : 3/8 ≤ bPoly u := by unfold bPoly; linarith
    have hu₃ : 0 ≤ u^3 := by positivity
    have hu₄ : u^4 ≤ u^3 := by
      rw [show (4:ℕ) = 3+1 by decide, pow_succ]
      exact mul_le_of_le_one_right hu₃ h
    have hsq : (bPoly u)^2 - (clipped u)^2 = u^3/8 + u^4/64 := by
      rw [hs, bPoly]
      ring
    have hd : 0 ≤ bPoly u - clipped u := by
      by_contra! hh
      have hh' := mul_pos (show 0 < clipped u - bPoly u by linarith)
        (show 0 < bPoly u + clipped u by linarith)
      nlinarith only [hh', hsq, hu₃, show 0 ≤ u^4 by positivity]
    rw [abs_of_nonpos (by linarith)]
    have hm := mul_le_mul_of_nonneg_right
      (show 3/8 ≤ bPoly u + clipped u by linarith) hd
    nlinarith only [hm, hsq, hu₄]
  · have hr : clipped u = 0 := by
      unfold clipped
      rw [max_eq_left (by linarith), Real.sqrt_zero]
    have hu₂ : 1 ≤ u^2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h.le)]
    have h22 : u^2 ≤ u^3 := by
      rw [show (3:ℕ) = 2+1 by decide, pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg u) h.le
    rw [hr, zero_sub, abs_neg]
    apply abs_le.mpr
    constructor <;> unfold bPoly
    · nlinarith only [sq_nonneg (u-1), h22]
    · nlinarith only [h, hu₂, h22]

noncomputable def weight (s : ℝ) : ℝ := Real.exp (-s) * Real.sqrt s

theorem weight_moment (m : ℕ) :
    (∫ s in Ioi (0 : ℝ), weight s * s^m) = Real.Gamma ((m : ℝ) + 3/2) := by
  rw [Real.Gamma_eq_integral (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs₀ : 0 < s := hs
  have he : (m : ℝ) + 3/2 - 1 = 1/2 + m := by ring
  dsimp only
  rw [he, Real.rpow_add hs₀, Real.rpow_natCast, ← Real.sqrt_eq_rpow, weight]
  ring

theorem gamma_three_half_pos : 0 < Real.Gamma (3/2) :=
  Real.Gamma_pos_of_pos (by norm_num)

theorem gamma_five_halves :
    Real.Gamma (5/2) = (3/2) * Real.Gamma (3/2) := by
  rw [show (5/2 : ℝ) = 3/2+1 by norm_num, Real.Gamma_add_one (by norm_num)]

theorem gamma_seven_halves :
    Real.Gamma (7/2) = (15/4) * Real.Gamma (3/2) := by
  rw [show (7/2 : ℝ) = 5/2+1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_five_halves]
  ring

theorem gamma_nine_halves :
    Real.Gamma (9/2) = (105/8) * Real.Gamma (3/2) := by
  rw [show (9/2 : ℝ) = 7/2+1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_seven_halves]
  ring

#print axioms clipped_error
#print axioms weight_moment
#print axioms gamma_nine_halves
end JBessel

namespace JBessel

private theorem int_moment (m : ℕ) :
    IntegrableOn (fun s : ℝ => weight s * s^m) (Ioi 0) := by
  by_contra h
  have hh := integral_undef h
  rw [weight_moment] at hh
  exact (Real.Gamma_pos_of_pos (by positivity)).ne' hh

noncomputable def clippedIntegral (z : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), weight s * clipped (s/(2*z))) / Real.Gamma (3/2)

theorem clippedIntegral_error {z : ℝ} (hz : 0 < z) :
    |clippedIntegral z - (1-3/(8*z)-15/(128*z^2))| ≤ 315/(512*z^3) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f : ℝ → ℝ := fun s => weight s * clipped (s/(2*z))
  let g : ℝ → ℝ := fun s => weight s * bPoly (s/(2*z))
  let B : ℝ := 3/(64*z^3)
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hfcont : Continuous f := by unfold f weight clipped; fun_prop
  have hfi : Integrable f μ := by
    have h0 := int_moment 0
    simp only [pow_zero, mul_one] at h0
    change Integrable weight μ at h0
    refine h0.mono hfcont.aestronglyMeasurable ?_
    filter_upwards [ha] with s hs
    have hw : 0 ≤ weight s := by unfold weight; positivity
    have hq : clipped (s/(2*z)) ≤ 1 := by
      unfold clipped
      have hh : max 0 (1-s/(2*z)) ≤ (1:ℝ) :=
        max_le (by norm_num) (by linarith [div_nonneg hs.le (show 0 ≤ 2*z by positivity)])
      simpa using Real.sqrt_le_sqrt hh
    have hq₀ : 0 ≤ clipped (s/(2*z)) := Real.sqrt_nonneg _
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg hq₀]
    exact mul_le_of_le_one_right hw hq
  let f₀ : ℝ → ℝ := weight
  let f₁ : ℝ → ℝ := fun s => (1/(4*z)) * (weight s * s^1)
  let f₂ : ℝ → ℝ := fun s => (1/(32*z^2)) * (weight s * s^2)
  have heq : g = fun s => f₀ s - f₁ s - f₂ s := by
    funext s
    dsimp [g, f₀, f₁, f₂, bPoly]
    field_simp
    ring
  have hi₀ : Integrable f₀ μ := by
    have h0 := int_moment 0
    simp only [pow_zero, mul_one] at h0
    exact h0
  have hi₁ : Integrable f₁ μ := (int_moment 1).const_mul _
  have hi₂ : Integrable f₂ μ := (int_moment 2).const_mul _
  have hgi : Integrable g μ := by rw [heq]; exact (hi₀.sub hi₁).sub hi₂
  have hgm : (∫ s, g s ∂μ) =
      (1-3/(8*z)-15/(128*z^2)) * Real.Gamma (3/2) := by
    rw [heq]
    change (∫ s, (f₀-f₁) s - f₂ s ∂μ) = _
    rw [integral_sub (hi₀.sub hi₁) hi₂]
    change (∫ s, f₀ s - f₁ s ∂μ) - (∫ s, f₂ s ∂μ) = _
    rw [integral_sub hi₀ hi₁]
    have h0 := weight_moment 0
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at h0
    change (∫ s, weight s ∂μ) - (∫ s, f₁ s ∂μ) - (∫ s, f₂ s ∂μ) = _
    rw [h0]
    unfold f₁ f₂
    rw [integral_const_mul, integral_const_mul]
    change Real.Gamma (3/2) - (1/(4*z)) * (∫ s in Ioi (0:ℝ), weight s * s^1) -
      (1/(32*z^2)) * (∫ s in Ioi (0:ℝ), weight s * s^2) = _
    rw [weight_moment, weight_moment]
    norm_num
    rw [gamma_five_halves, gamma_seven_halves]
    ring
  have hnorm : |(∫ s, f s ∂μ) - (∫ s, g s ∂μ)| ≤ B * Real.Gamma (9/2) := by
    rw [← integral_sub hfi hgi]
    have hbnd : (fun s => ‖f s - g s‖) ≤ᵐ[μ] fun s => B * (weight s * s^3) := by
      filter_upwards [ha] with s hs
      have hw : 0 ≤ weight s := by unfold weight; positivity
      have h := clipped_error (div_nonneg hs.le (show 0 ≤ 2*z by positivity))
      change ‖f s - g s‖ ≤ _
      rw [show f s - g s = weight s * (clipped (s/(2*z)) - bPoly (s/(2*z))) by
        dsimp [f,g]; ring, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
      dsimp [B]
      field_simp
      ring
    have hI : Integrable (fun s => B * (weight s * s^3)) μ := (int_moment 3).const_mul _
    calc
      _ = ‖∫ s, f s - g s ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s, ‖f s - g s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, B * (weight s * s^3) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI hbnd
      _ = B * Real.Gamma (9/2) := by
        rw [integral_const_mul]
        have h := weight_moment 3
        norm_num at h
        rw [h]
  have hG := gamma_three_half_pos
  change |(∫ s, f s ∂μ) / Real.Gamma (3/2) - (1-3/(8*z)-15/(128*z^2))| ≤ _
  rw [show (∫ s, f s ∂μ) / Real.Gamma (3/2) - (1-3/(8*z)-15/(128*z^2)) =
      ((∫ s, f s ∂μ) - (∫ s, g s ∂μ)) / Real.Gamma (3/2) by
        rw [hgm]; field_simp]
  rw [abs_div, abs_of_pos hG]
  refine (div_le_div_of_nonneg_right hnorm hG.le).trans_eq ?_
  rw [gamma_nine_halves]
  dsimp [B]
  field_simp
  ring

#print axioms clippedIntegral_error
end JBessel

namespace JBessel

noncomputable def poissonI₁ (z : ℝ) : ℝ :=
  (z / Real.pi) * ∫ t in (-1:ℝ)..1, Real.exp (z*t) * Real.sqrt (1-t^2)

theorem gamma_three_half : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem poissonI₁_eq_clippedIntegral {z : ℝ} (hz : 0 < z) :
    poissonI₁ z = Real.exp z / Real.sqrt (2*Real.pi*z) * clippedIntegral z := by
  let f : ℝ → ℝ := fun t => Real.exp (z*t) * Real.sqrt (1-t^2)
  let w : ℝ → ℝ := fun s => weight s * clipped (s/(2*z))
  let C : ℝ := Real.exp z * Real.sqrt (2/z)
  have hc : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz.ne')
  have hleft : -z⁻¹ * 0 + 1 = 1 := by ring
  have hright : -z⁻¹ * (2*z) + 1 = -1 := by field_simp; ring
  have hA := intervalIntegral.integral_comp_mul_add
    (a := 0) (b := 2*z) f (c := -z⁻¹) hc 1
  rw [hleft, hright, intervalIntegral.integral_symm (f := f) (-1) 1] at hA
  simp only [inv_neg, inv_inv, smul_eq_mul, neg_mul_neg] at hA
  have hz2 : 0 ≤ 2*z := by positivity
  have hint : (∫ s in (0:ℝ)..(2*z), f (-z⁻¹*s + 1)) = C * ∫ s in Ioi (0:ℝ), w s := by
    rw [intervalIntegral.integral_of_le hz2, ← integral_const_mul]
    have hset : (∫ s in Ioi (0:ℝ), C * w s) = ∫ s in Ioc (0:ℝ) (2*z), C * w s := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1)
      intro s hs
      have hs0 : 0 < s := hs.1
      have hs2 : 2*z < s := by
        by_contra! hab
        exact hs.2 ⟨hs0, hab⟩
      have hc0 : clipped (s/(2*z)) = 0 := by
        unfold clipped
        have h1 : 1 ≤ s/(2*z) := (le_div_iff₀ (by positivity)).2 (by linarith)
        rw [max_eq_left (by linarith), Real.sqrt_zero]
      simp [w, hc0]
    rw [hset]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs2 : s ≤ 2*z := hs.2
    have hup : s/(2*z) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hprod : 1 - (-z⁻¹*s+1)^2 =
        (2/z) * (s * max 0 (1-s/(2*z))) := by
      rw [max_eq_right (by linarith)]
      field_simp
      ring
    have he : z*(-z⁻¹*s+1) = z-s := by field_simp; ring
    change f (-z⁻¹*s+1) = C*w s
    unfold f C w weight clipped
    rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ 2/z),
      Real.sqrt_mul hs0.le, he, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hint] at hA
  have hπ := Real.pi_pos
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hπ
  have hsZ : 0 < Real.sqrt (2*Real.pi*z) := by positivity
  have hsprod : Real.sqrt (2/z) * Real.sqrt (2*Real.pi*z) = 2*Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/z)]
    have he : (2/z)*(2*Real.pi*z) = 4*Real.pi := by field_simp; ring
    rw [he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hpref : Real.sqrt (2/z) / Real.pi =
      1 / (Real.sqrt (2*Real.pi*z) * Real.Gamma (3/2)) := by
    rw [gamma_three_half]
    apply (div_eq_div_iff hπ.ne' (by positivity)).2
    calc
      _ = (Real.sqrt (2/z)*Real.sqrt (2*Real.pi*z)) * (Real.sqrt Real.pi / 2) := by ring
      _ = _ := by rw [hsprod]; nlinarith [Real.sq_sqrt hπ.le]
  have hq : (∫ t in (-1:ℝ)..1, f t) = (C * ∫ s in Ioi (0:ℝ), w s) / z := by
    apply (eq_div_iff hz.ne').2
    simpa only [mul_comm] using hA.symm
  change (z / Real.pi) * (∫ t in (-1:ℝ)..1, f t) =
    Real.exp z / Real.sqrt (2*Real.pi*z) * ((∫ s in Ioi (0:ℝ), w s) / Real.Gamma (3/2))
  rw [hq]
  dsimp only [C]
  calc
    _ = (Real.sqrt (2/z) / Real.pi) * (Real.exp z * ∫ s in Ioi (0:ℝ), w s) := by
      field_simp
    _ = _ := by rw [hpref]; ring

theorem poissonI₁_normalized_error {z : ℝ} (hz : 0 < z) :
    |poissonI₁ z / (Real.exp z / Real.sqrt (2*Real.pi*z)) -
      (1-3/(8*z)-15/(128*z^2))| ≤ 315/(512*z^3) := by
  have hπ := Real.pi_pos
  have hpos : 0 < Real.exp z / Real.sqrt (2*Real.pi*z) := by positivity
  rw [poissonI₁_eq_clippedIntegral hz, mul_div_cancel_left₀ _ hpos.ne']
  exact clippedIntegral_error hz

theorem poissonI₁_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ poissonI₁ z := by
  unfold poissonI₁
  apply mul_nonneg (div_nonneg hz Real.pi_pos.le)
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)

theorem poissonI₁_le {z : ℝ} (hz : 0 ≤ z) :
    poissonI₁ z ≤ (z/2) * Real.exp z := by
  let f : ℝ → ℝ := fun t => Real.exp (z*t) * Real.sqrt (1-t^2)
  let g : ℝ → ℝ := fun t => Real.exp z * Real.sqrt (1-t^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (-1 : ℝ)) (b := 1)
    (by norm_num) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hz (sub_nonneg.mpr ht.2)]))
      (Real.sqrt_nonneg _))
  have hπ := Real.pi_pos
  calc
    _ ≤ (z/Real.pi) * ∫ t in (-1:ℝ)..1, g t :=
      mul_le_mul_of_nonneg_left h (div_nonneg hz hπ.le)
    _ = _ := by
      unfold g
      rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
      field_simp

#print axioms poissonI₁_le
#print axioms poissonI₁_eq_clippedIntegral
#print axioms poissonI₁_normalized_error
end JBessel

namespace JBessel

noncomputable def radTerm (A : ℕ → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  A (j+2) / ((j : ℝ)+2) * poissonI₁ (z/((j : ℝ)+2))

noncomputable def radWeight (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  |A (j+2)| / ((j : ℝ)+2)^2

theorem radTerm_le {A : ℕ → ℝ} {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    |radTerm A z j| ≤ ((z/2) * Real.exp (z/2)) * radWeight A j := by
  let k : ℝ := (j : ℝ)+2
  have hk : 0 < k := by dsimp [k]; positivity
  have hk2 : 2 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hzdiv : 0 ≤ z/k := div_nonneg hz hk.le
  have harg : z/k ≤ z/2 := div_le_div_of_nonneg_left hz (by norm_num) hk2
  have h : poissonI₁ (z/k) ≤ (z/k/2) * Real.exp (z/2) :=
    (poissonI₁_le hzdiv).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity))
  change |A (j+2) / k * poissonI₁ (z/k)| ≤
    ((z/2)*Real.exp (z/2)) * (|A (j+2)|/k^2)
  rw [abs_mul, abs_div, abs_of_pos hk, abs_of_nonneg (poissonI₁_nonneg hzdiv)]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg (abs_nonneg _) hk.le)).trans_eq ?_
  field_simp

theorem radTail_bound {A : ℕ → ℝ} {z M : ℝ} (hz : 0 ≤ z)
    (hS : Summable (radWeight A)) (hM : (∑' j, radWeight A j) ≤ M) :
    Summable (fun j => |radTerm A z j|) ∧
      |∑' j, radTerm A z j| ≤ ((z/2)*Real.exp (z/2)) * M := by
  let B : ℝ := (z/2)*Real.exp (z/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : Summable (fun j => B * radWeight A j) := hS.mul_left _
  have habs : Summable (fun j => |radTerm A z j|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (radTerm_le hz) hsum
  refine ⟨habs, ?_⟩
  have hn : Summable (fun j => ‖radTerm A z j‖) := by simpa only [Real.norm_eq_abs] using habs
  calc
    _ ≤ (∑' j, |radTerm A z j|) := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ (∑' j, B * radWeight A j) := habs.tsum_le_tsum (radTerm_le hz) hsum
    _ = B * ∑' j, radWeight A j := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hM hB

#print axioms radTail_bound

end JBessel

namespace JBessel

private theorem exp_base_lower : 1700000 < Real.exp (72/5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 72/5) 23
  refine lt_of_lt_of_le ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem envelope_monotone {t : ℝ} (ht : 12/5 ≤ t) :
    t ^ (9/2:ℝ) * Real.exp (-6*t) ≤
      (12/5:ℝ) ^ (9/2:ℝ) * Real.exp (-(72/5)) := by
  have ht0 : 0 < t := by linarith
  have hb : (0:ℝ) < 12/5 := by norm_num
  have h := Real.log_le_sub_one_of_pos (div_pos ht0 hb)
  rw [Real.log_div ht0.ne' hb.ne'] at h
  have halg : t/(12/5) = (5/12)*t := by ring
  rw [halg] at h
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem base_power_le : (12/5:ℝ) ^ (9/2:ℝ) ≤ 57 := by
  have hb : (0:ℝ) < 12/5 := by norm_num
  have hs : Real.sqrt (12/5) ≤ (8/5:ℝ) := by
    have h := Real.sq_sqrt hb.le
    have hn := Real.sqrt_nonneg (12/5)
    nlinarith
  rw [show (9/2:ℝ) = ((4:ℕ):ℝ)+1/2 by norm_num, Real.rpow_add hb,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [show (12/5:ℝ)^4 = 20736/625 by norm_num]
  linarith

theorem rad_exponential_constant {n : ℝ} (hn : 6 ≤ n) :
    200 * Real.pi^2 * Real.sqrt 2 * n ^ (9/4:ℝ) *
      Real.exp (-(2 * Real.pi * Real.sqrt n)) < 94/1000 := by
  have hn0 : 0 ≤ n := by linarith
  let t := Real.sqrt n
  have ht : 12/5 ≤ t := by
    have hs : t^2 = n := Real.sq_sqrt hn0
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith
  have ht0 : 0 < t := by linarith
  have hpow : n ^ (9/4:ℝ) = t ^ (9/2:ℝ) := by
    unfold t
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0]
    norm_num
  have hpi : Real.pi ≤ (22/7:ℝ) := by linarith [Real.pi_lt_d20]
  have hs : Real.sqrt 2 ≤ (99/70:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hps : Real.pi^2 ≤ (22/7:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le hpi 2
  have hcoef : 200 * Real.pi^2 * Real.sqrt 2 ≤ (2800:ℝ) := by
    calc
      _ ≤ 200 * (22/7:ℝ)^2 * (99/70:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have he : Real.exp (-(2*Real.pi*t)) ≤ Real.exp (-6*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) ht0.le]
  have hebase : Real.exp (-(72/5)) < 1 / 1700000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) exp_base_lower
  have htpow : 0 ≤ t ^ (9/2:ℝ) := by positivity
  change 200 * Real.pi^2 * Real.sqrt 2 * n ^ (9/4:ℝ) *
    Real.exp (-(2 * Real.pi * t)) < 94/1000
  rw [hpow]
  calc
    _ ≤ 2800 * (t ^ (9/2:ℝ) * Real.exp (-6*t)) := by
      rw [← mul_assoc]
      have h := mul_le_mul_of_nonneg_left he htpow
      calc
        _ ≤ 2800 * t ^ (9/2:ℝ) * Real.exp (-(2*Real.pi*t)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef htpow) (Real.exp_pos _).le
        _ ≤ _ := by
          simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2800 by norm_num)
    _ ≤ 2800 * ((12/5:ℝ) ^ (9/2:ℝ) * Real.exp (-(72/5))) :=
      mul_le_mul_of_nonneg_left (envelope_monotone ht) (by norm_num)
    _ ≤ 2800 * (57 * (1/1700000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul base_power_le hebase.le (Real.exp_pos _).le (by norm_num)
    _ < _ := by norm_num

#print axioms rad_exponential_constant
end JBessel


namespace JTwoTerm

private theorem log_sub_le_on_half {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    Real.log a - Real.log b ≤ 2 * |a - b| := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  rw [← Real.log_div ha₀.ne' hb₀.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)).trans ?_
  rw [div_sub_one hb₀.ne']
  apply (div_le_iff₀ hb₀).2
  have h₁ := le_abs_self (a - b)
  have h₂ := mul_nonneg (abs_nonneg (a - b)) (show 0 ≤ 2 * b - 1 by linarith)
  nlinarith only [h₁, h₂]

theorem abs_log_sub_le_twice_abs_sub {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  refine abs_le.mpr ⟨?_, log_sub_le_on_half ha hb⟩
  have h := log_sub_le_on_half hb ha
  rw [abs_sub_comm b a] at h
  linarith

/-- Converts a relative coefficient error to an error for its logarithm. -/
theorem scaled_log_error {c S d ε : ℝ} (hS : 0 < S) (hd : 9 / 10 ≤ d)
    (hε : ε ≤ 2 / 5) (h : |c - S * d| ≤ S * ε) :
    |Real.log c - Real.log (S * d)| ≤ 2 * ε := by
  have hnorm : |c / S - d| ≤ ε := by
    have heq : c / S - d = (c - S * d) / S := by field_simp
    rw [heq, abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).2 (by simpa only [mul_comm] using h)
  have hc : 1 / 2 ≤ c / S := by
    have hh := (abs_le.mp hnorm).1
    linarith
  have hd₀ : 0 < d := by linarith
  have hc₀ : 0 < c := (div_pos_iff_of_pos_right hS).mp (by linarith)
  have hlog := abs_log_sub_le_twice_abs_sub hc (show 1 / 2 ≤ d by linarith)
  rw [Real.log_div hc₀.ne' hS.ne'] at hlog
  rw [Real.log_mul hS.ne' hd₀.ne']
  rw [show Real.log c - (Real.log S + Real.log d) =
      Real.log c - Real.log S - Real.log d by ring]
  exact hlog.trans (by linarith)

noncomputable def liPoly (x : ℝ) : ℝ :=
  let u := (Real.sqrt x)⁻¹
  1 - 3 / (32 * Real.pi) * u - 15 / (2048 * Real.pi ^ 2) * u ^ 2

noncomputable def liScale (x : ℝ) : ℝ :=
  Real.exp (4 * Real.pi * Real.sqrt x) / (Real.sqrt 2 * x ^ (3 / 4 : ℝ))

theorem liPoly_lower {x : ℝ} (hx : 6 ≤ x) : 9 / 10 ≤ liPoly x := by
  have hs : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ x by linarith)
  have hu : (Real.sqrt x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hu₀ : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  have hp := Real.pi_gt_three
  have hp₀ : 0 < Real.pi := by linarith
  have hpi (k : ℕ) : (3 : ℝ)^k ≤ Real.pi^k :=
    pow_le_pow_left₀ (by norm_num) hp.le _
  have hb₁ : 3 / (32 * Real.pi) ≤ (4 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hb₂ : 15 / (2048 * Real.pi ^ 2) ≤ (1 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have h := hpi 2
    norm_num at h
    linarith
  have hpow (k : ℕ) : ((Real.sqrt x)⁻¹)^k ≤ 1 := by
    simpa using pow_le_pow_left₀ hu₀ hu k
  unfold liPoly
  dsimp only
  have h₁ := (mul_le_of_le_one_right (show 0 ≤ 3 / (32 * Real.pi) by positivity) hu).trans hb₁
  have h₂ := (mul_le_of_le_one_right (show 0 ≤ 15 / (2048 * Real.pi ^ 2) by positivity) (hpow 2)).trans hb₂
  linarith

noncomputable def liLogModel (x : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt x - (1 / 2) * Real.log 2 - (3 / 4) * Real.log x +
    Real.log (liPoly x)

theorem li_log_model_eq {x : ℝ} (hx : 6 ≤ x) :
    Real.log (liScale x * liPoly x) = liLogModel x := by
  have hx₀ : 0 < x := by linarith
  have hl := liPoly_lower hx
  have hd : 0 < liPoly x := by linarith
  have hS : 0 < liScale x := by unfold liScale; positivity
  rw [Real.log_mul hS.ne' hd.ne']
  unfold liScale liLogModel
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow (2 : ℝ),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hx₀]
  ring

end JTwoTerm


open Set

namespace JTwoTerm

/-- Curvature controls the centered second difference at unit spacing. -/
theorem second_diff_le_neg_of_hasDerivAt2 {F F₁ F₂ : ℝ → ℝ} {n K : ℝ}
    (hF : ContinuousOn F (Icc (n - 1) (n + 1)))
    (h₁ : ∀ x ∈ Ioo (n - 1) (n + 1), HasDerivAt F (F₁ x) x)
    (h₂ : ∀ x ∈ Ioo (n - 1) (n + 1), HasDerivAt F₁ (F₂ x) x)
    (hK : ∀ x ∈ Ioo (n - 1) (n + 1), F₂ x ≤ -K) :
    F (n + 1) - 2 * F n + F (n - 1) ≤ -K := by
  let G : ℝ → ℝ := fun x => F x + (K / 2) * x ^ 2
  let G₁ : ℝ → ℝ := fun x => F₁ x + K * x
  let G₂ : ℝ → ℝ := fun x => F₂ x + K
  have hc : ContinuousOn G (Icc (n - 1) (n + 1)) := by
    exact hF.add (by fun_prop)
  have hg₁ (x : ℝ) (hx : x ∈ Ioo (n - 1) (n + 1)) :
      HasDerivAt G (G₁ x) x := by
    have hq : HasDerivAt (fun y : ℝ => (K / 2) * y ^ 2) (K * x) x := by
      have hh : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      exact (hh.const_mul (K / 2)).congr_deriv (by ring)
    exact (h₁ x hx).add hq
  have hg₂ (x : ℝ) (hx : x ∈ Ioo (n - 1) (n + 1)) :
      HasDerivAt G₁ (G₂ x) x := by
    have hq : HasDerivAt (fun y : ℝ => K * y) K x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul K
    exact (h₂ x hx).add hq
  have hconc : ConcaveOn ℝ (Icc (n - 1) (n + 1)) G := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := G₁) (f'' := G₂) hc ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg₁ x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg₂ x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      change F₂ x + K ≤ 0
      linarith [hK x hx]
  have hLR : n - 1 ≤ n + 1 := by linarith
  have hm : (1 / 2 : ℝ) • G (n - 1) + (1 / 2 : ℝ) • G (n + 1) ≤
      G ((1 / 2 : ℝ) • (n - 1) + (1 / 2 : ℝ) • (n + 1)) := by
    exact hconc.2 (left_mem_Icc.mpr hLR) (right_mem_Icc.mpr hLR)
      (by norm_num) (by norm_num) (by norm_num)
  have hn : (1 / 2 : ℝ) • (n - 1) + (1 / 2 : ℝ) • (n + 1) = n := by
    simp only [smul_eq_mul]
    ring
  rw [hn] at hm
  simp only [smul_eq_mul, G] at hm
  have hq : (K / 2) * (n + 1)^2 - 2 * ((K / 2) * n^2) +
      (K / 2) * (n - 1)^2 = K := by ring
  linarith

/-- Adding an error with a small enough three-point budget preserves negative curvature. -/
theorem second_diff_neg_of_error_budget {F L : ℝ → ℝ} {n K EL EM ER : ℝ}
    (hF : F (n + 1) - 2 * F n + F (n - 1) ≤ -K)
    (hL : |L (n - 1) - F (n - 1)| ≤ EL)
    (hM : |L n - F n| ≤ EM)
    (hR : |L (n + 1) - F (n + 1)| ≤ ER)
    (hbudget : ER + 2 * EM + EL < K) :
    L (n + 1) - 2 * L n + L (n - 1) < 0 := by
  have huL := (abs_le.mp hL).2
  have hlM := (abs_le.mp hM).1
  have huR := (abs_le.mp hR).2
  linarith

/-- A rational error envelope sufficient for every center in the analytic range. -/
theorem inverse_square_budget {n : ℝ} (hn : 7 ≤ n) :
    4 / (10000 * (n - 1)^2) < 1 / (n + 1)^2 := by
  have h₀ : 0 < n - 1 := by linarith
  have h₁ : 0 < n + 1 := by linarith
  have hsq : (n + 1)^2 ≤ 4 * (n - 1)^2 := by
    have hab : n + 1 ≤ 2 * (n - 1) := by linarith
    have hh := mul_self_le_mul_self h₁.le hab
    nlinarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hp := sq_pos_of_pos h₀
  nlinarith

/-- A positive sequence with a sufficiently accurate logarithmic approximation. -/
theorem strict_log_concave_of_approx {F c : ℝ → ℝ} {n K EL EM ER : ℝ}
    (hcL : 0 < c (n - 1)) (hcM : 0 < c n) (hcR : 0 < c (n + 1))
    (hF : F (n + 1) - 2 * F n + F (n - 1) ≤ -K)
    (hL : |Real.log (c (n - 1)) - F (n - 1)| ≤ EL)
    (hM : |Real.log (c n) - F n| ≤ EM)
    (hR : |Real.log (c (n + 1)) - F (n + 1)| ≤ ER)
    (hbudget : ER + 2 * EM + EL < K) :
    c (n - 1) * c (n + 1) < c n ^ 2 := by
  have hh := second_diff_neg_of_error_budget (L := fun x => Real.log (c x))
    hF hL hM hR hbudget
  apply (Real.log_lt_log_iff (mul_pos hcL hcR) (pow_pos hcM 2)).mp
  rw [Real.log_mul hcL.ne' hcR.ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

#print axioms second_diff_le_neg_of_hasDerivAt2
#print axioms second_diff_neg_of_error_budget
#print axioms inverse_square_budget
#print axioms strict_log_concave_of_approx

end JTwoTerm

namespace JTwoTerm
open Set

noncomputable def u (x : ℝ) : ℝ := (Real.sqrt x)⁻¹
private noncomputable def A : ℝ := 3 / (32 * Real.pi)
private noncomputable def B : ℝ := 15 / (2048 * Real.pi ^ 2)

private theorem u_pos {x : ℝ} (hx : 0 < x) : 0 < u x := by
  exact inv_pos.mpr (Real.sqrt_pos.2 hx)

private theorem u_sq {x : ℝ} (hx : 0 ≤ x) : (u x)^2 = x⁻¹ := by
  rw [u, inv_pow, Real.sq_sqrt hx]

private theorem u_le_one {x : ℝ} (hx : 1 ≤ x) : u x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  simpa using Real.sqrt_le_sqrt hx

private theorem hasDerivAt_u {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (-(1/2 : ℝ) * (u x)^3) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  apply ((Real.hasDerivAt_sqrt hx.ne').inv hs).congr_deriv
  unfold u
  field_simp

theorem hasDerivAt_u_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (u t)^k) (-(k : ℝ)/2 * (u x)^(k+2)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k =>
    apply ((hasDerivAt_u hx).fun_pow (k+1)).congr_deriv
    have hh : k+1-1 = k := by omega
    rw [hh]
    simp only [Nat.cast_succ, pow_succ]
    ring

noncomputable def liPoly₁ (x : ℝ) : ℝ :=
  A/2*(u x)^3 + B*(u x)^4

noncomputable def liPoly₂ (x : ℝ) : ℝ :=
  -(3*A/4*(u x)^5 + 2*B*(u x)^6)

theorem hasDerivAt_liPoly {x : ℝ} (hx : 0 < x) :
    HasDerivAt liPoly (liPoly₁ x) x := by
  have hA := (hasDerivAt_u_pow 1 hx).const_mul A
  have hB := (hasDerivAt_u_pow 2 hx).const_mul B
  have hh := ((hasDerivAt_const x (1:ℝ)).sub hA).sub hB
  have ht : HasDerivAt
      (fun y => 1 - A*(u y)^1 - B*(u y)^2)
      (liPoly₁ x) x := by
    refine hh.congr_deriv ?_
    unfold liPoly₁
    norm_num
    ring
  unfold liPoly
  simpa only [A, B, u, pow_one] using ht

theorem hasDerivAt_liPoly₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt liPoly₁ (liPoly₂ x) x := by
  have hA := (hasDerivAt_u_pow 3 hx).const_mul (A/2)
  have hB := (hasDerivAt_u_pow 4 hx).const_mul B
  apply (hA.add hB).congr_deriv
  unfold liPoly₂
  norm_num
  ring

theorem liPoly₂_nonpos {x : ℝ} (hx : 0 < x) : liPoly₂ x ≤ 0 := by
  have hu := u_pos hx
  have hp := Real.pi_pos
  unfold liPoly₂ A B
  exact neg_nonpos.mpr (by positivity)

noncomputable def liModel₁ (x : ℝ) : ℝ :=
  (2*Real.pi)*u x - (3/4)*(u x)^2 + liPoly₁ x / liPoly x

noncomputable def liModel₂ (x : ℝ) : ℝ :=
  -Real.pi*(u x)^3 + (3/4)*(u x)^4 +
    (liPoly₂ x * liPoly x - liPoly₁ x ^ 2) / liPoly x ^ 2

theorem hasDerivAt_liLogModel {x : ℝ} (hx : 6 ≤ x) :
    HasDerivAt liLogModel (liModel₁ x) x := by
  have hx₀ : 0 < x := by linarith
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx₀).ne'
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hS := (Real.hasDerivAt_sqrt hx₀.ne').const_mul (4*Real.pi)
  have hC := hasDerivAt_const x ((1/2 : ℝ)*Real.log 2)
  have hX := (Real.hasDerivAt_log hx₀.ne').const_mul (3/4)
  have hD := (hasDerivAt_liPoly hx₀).log hd.ne'
  apply (((hS.sub hC).sub hX).add hD).congr_deriv
  rw [liModel₁, u_sq hx₀.le]
  unfold u
  field_simp
  ring

theorem hasDerivAt_liModel₁ {x : ℝ} (hx : 6 ≤ x) :
    HasDerivAt liModel₁ (liModel₂ x) x := by
  have hx₀ : 0 < x := by linarith
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hS := (hasDerivAt_u hx₀).const_mul (2*Real.pi)
  have hX := (hasDerivAt_u_pow 2 hx₀).const_mul (3/4)
  have hD := (hasDerivAt_liPoly₁ hx₀).div (hasDerivAt_liPoly hx₀) hd.ne'
  apply ((hS.sub hX).add hD).congr_deriv
  unfold liModel₂
  norm_num
  ring

theorem liModel₂_curvature {x y : ℝ} (hx : 6 ≤ x) (hxy : x ≤ y) :
    liModel₂ x ≤ -(2 / (Real.sqrt y)^3) := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hs₀ := u_pos hx₀
  have hs := u_le_one (show 1 ≤ x by linarith)
  have hd : 0 < liPoly x := by linarith [liPoly_lower hx]
  have hlog : (liPoly₂ x * liPoly x - liPoly₁ x ^ 2) / liPoly x ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (liPoly₂_nonpos hx₀) hd.le).trans (sq_nonneg _))
  have hpow : (u x)^4 ≤ (u x)^3 := by
    rw [pow_succ (u x) 3]
    exact mul_le_of_le_one_right (by positivity) hs
  have hpi : 3*(u x)^3 ≤ Real.pi*(u x)^3 :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  have hK : 1 / (Real.sqrt y)^3 ≤ (u x)^3 := by
    rw [u, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy) 3)
  rw [show -(2 / (Real.sqrt y)^3) = -2 * (1 / (Real.sqrt y)^3) by ring]
  unfold liModel₂
  nlinarith only [hlog, hpow, hpi, hK, show 0 ≤ (u x)^3 by positivity]

#print axioms hasDerivAt_liLogModel
#print axioms hasDerivAt_liModel₁
#print axioms liModel₂_curvature
end JTwoTerm

namespace JTwoTerm


/-- The weaker coefficient estimate sufficient for the two-term model. -/
def TwoTermEstimate (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    |c n / liScale n - liPoly n| ≤ (95/1000) / (Real.sqrt (n:ℝ))^3

theorem twoTerm_log_error {c : ℕ → ℝ} (h : TwoTermEstimate c) {n : ℕ} (hn : 6 ≤ n) :
    |Real.log (c n) - liLogModel n| ≤ (1/5) / (Real.sqrt (n:ℝ))^3 := by
  have hx : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0:ℝ) < n := by linarith
  have hS : 0 < liScale n := by unfold liScale; positivity
  have hs : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
  have hcub : 1 ≤ (Real.sqrt (n:ℝ))^3 := by
    simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hs 3
  have he : (95/1000:ℝ)/(Real.sqrt (n:ℝ))^3 ≤ 2/5 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hh := h n hn
  rw [show c n / liScale n - liPoly n = (c n-liScale n*liPoly n)/liScale n by field_simp,
    abs_div, abs_of_pos hS] at hh
  have hb := (div_le_iff₀ hS).mp hh
  rw [← li_log_model_eq hx]
  refine (scaled_log_error hS (liPoly_lower hx) he (by simpa only [mul_comm] using hb)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem twoTerm_budget {n : ℝ} (hn : 7 ≤ n) :
    (4/5) / (Real.sqrt (n-1))^3 < 2 / (Real.sqrt (n+1))^3 := by
  have hL : 0 < n-1 := by linarith
  have hR : 0 < n+1 := by linarith
  have hsL : 0 < Real.sqrt (n-1) := Real.sqrt_pos.2 hL
  have hsR : 0 < Real.sqrt (n+1) := Real.sqrt_pos.2 hR
  have hsqL := Real.sq_sqrt hL.le
  have hsqR := Real.sq_sqrt hR.le
  have hs : Real.sqrt (n+1) ≤ (6/5)*Real.sqrt (n-1) := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (6/5)*Real.sqrt (n-1) by positivity) h
    nlinarith
  have hs3 := pow_le_pow_left₀ hsR.le hs 3
  rw [mul_pow] at hs3
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hh : 0 < (Real.sqrt (n-1))^3 := by positivity
  nlinarith only [hs3, hh]

/-- The entire analytic tail follows from the two-term estimate. -/
theorem strict_log_concave_tail_of_twoTerm {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) (hEst : TwoTermEstimate c) {n : ℕ} (hn : 7 ≤ n) :
    c (n - 1) * c (n + 1) < c n ^ 2 := by
  let L : ℝ → ℝ := fun x => c ⌊x⌋₊
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hcastL : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
  have hcastR : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  have hLL : L ((n : ℝ) - 1) = c (n - 1) := by
    rw [← hcastL]
    simp [L]
  have hLM : L (n : ℝ) = c n := by simp [L]
  have hLR : L ((n : ℝ) + 1) = c (n + 1) := by
    rw [← hcastR]
    simp only [L, Nat.floor_natCast]
  have hcurv : liLogModel ((n : ℝ) + 1) - 2*liLogModel n +
      liLogModel ((n : ℝ) - 1) ≤ -(2 / (Real.sqrt ((n : ℝ) + 1))^3) := by
    apply second_diff_le_neg_of_hasDerivAt2
      (F₁ := liModel₁) (F₂ := liModel₂)
    · intro x hx
      exact (hasDerivAt_liLogModel (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      exact hasDerivAt_liLogModel (by linarith [hx.1])
    · intro x hx
      exact hasDerivAt_liModel₁ (by linarith [hx.1])
    · intro x hx
      simpa only [neg_div] using liModel₂_curvature (by linarith [hx.1]) hx.2.le
  let E : ℝ := (1/5) / (Real.sqrt ((n : ℝ) - 1))^3
  have he (x : ℝ) (hx : (n : ℝ) - 1 ≤ x) : (1/5) / (Real.sqrt x)^3 ≤ E := by
    have hpx : 0 < x := by linarith
    have hpos : 0 < (n : ℝ) - 1 := by linarith
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hx) 3
  have errL : |Real.log (L ((n : ℝ) - 1)) - liLogModel ((n : ℝ) - 1)| ≤ E := by
    rw [hLL, ← hcastL]
    exact (twoTerm_log_error hEst (show 6 ≤ n - 1 by omega)).trans
      (he _ (by rw [hcastL]))
  have errM : |Real.log (L (n : ℝ)) - liLogModel n| ≤ E := by
    rw [hLM]
    exact (twoTerm_log_error hEst (show 6 ≤ n by omega)).trans (he _ (by linarith))
  have errR : |Real.log (L ((n : ℝ) + 1)) - liLogModel ((n : ℝ) + 1)| ≤ E := by
    rw [hLR, ← hcastR]
    exact (twoTerm_log_error hEst (show 6 ≤ n + 1 by omega)).trans
      (he _ (by rw [hcastR]; linarith))
  have hbudget : E + 2*E + E < 2 / (Real.sqrt ((n : ℝ) + 1))^3 := by
    unfold E
    rw [show (1/5) / (Real.sqrt ((n : ℝ) - 1))^3 +
      2 * ((1/5) / (Real.sqrt ((n : ℝ) - 1))^3) + (1/5) / (Real.sqrt ((n : ℝ) - 1))^3 =
      (4/5) / (Real.sqrt ((n : ℝ) - 1))^3 by ring]
    exact twoTerm_budget hnR
  have ht := strict_log_concave_of_approx (F := liLogModel) (c := L) (n := (n : ℝ))
    (by rw [hLL]; exact hc _) (by rw [hLM]; exact hc _) (by rw [hLR]; exact hc _)
    hcurv errL errM errR hbudget
  rwa [hLL, hLM, hLR] at ht

theorem strict_log_concave_of_twoTerm {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) (hEst : TwoTermEstimate c)
    (hsmall : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → c (i - 1) * c (i + 1) < c i ^ 2)
    {n : ℕ} (hn : 1 ≤ n) : c (n - 1) * c (n + 1) < c n ^ 2 := by
  by_cases h : 7 ≤ n
  · exact strict_log_concave_tail_of_twoTerm hc hEst h
  · exact hsmall n hn (by omega)

#print axioms strict_log_concave_tail_of_twoTerm
#print axioms strict_log_concave_of_twoTerm
end JTwoTerm

namespace JTwoTerm

noncomputable def radZ (n : ℕ) : ℝ := 4 * Real.pi * Real.sqrt n

/-- Exact expansion, with I₁ expressed by its Poisson integral and the tail indexed from k=2. -/
def RademacherRepresentation (c : ℕ → ℝ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    c n = (2 * Real.pi / Real.sqrt n) *
      (JBessel.poissonI₁ (radZ n) + ∑' j, JBessel.radTerm (A n) (radZ n) j)

/-- Absolute weighted Kloosterman budget, including summability. -/
def KloostermanBudget (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    Summable (JBessel.radWeight (A n)) ∧ (∑' j, JBessel.radWeight (A n) j) ≤ 50

theorem twoTerm_of_rademacher {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hR : RademacherRepresentation c A) (hA : KloostermanBudget A) :
    TwoTermEstimate c := by
  intro n hn
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  let t : ℝ := Real.sqrt n
  let z : ℝ := radZ n
  let N : ℝ := Real.exp z / Real.sqrt (2*Real.pi*z)
  let T : ℝ := ∑' j, JBessel.radTerm (A n) z j
  have ht : 0 < t := Real.sqrt_pos.2 hn₀
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hπ := Real.pi_pos
  have hzdef : z = 4*Real.pi*t := rfl
  have hz : 0 < z := by rw [hzdef]; positivity
  have hN : 0 < N := by unfold N; positivity
  have hroot : Real.sqrt (2*Real.pi*z) = (2*Real.pi)*Real.sqrt 2*Real.sqrt t := by
    rw [hzdef, show 2*Real.pi*(4*Real.pi*t) = (2*Real.pi)^2*(2*t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hpow (m : ℕ) :
      (n:ℝ) ^ (((m:ℝ)+1/2)/2) = t^m * Real.sqrt t := by
    rw [show ((m:ℝ)+1/2)/2 = (1/2)*((m:ℝ)+1/2) by ring,
      Real.rpow_mul hn₀.le, ← Real.sqrt_eq_rpow, Real.rpow_add ht,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hthree : (n:ℝ) ^ (3/4:ℝ) = t * Real.sqrt t := by
    simpa only [Nat.cast_one, pow_one, show ((1:ℝ)+1/2)/2 = 3/4 by ring] using hpow 1
  have hnine : (n:ℝ) ^ (9/4:ℝ) = t^4 * Real.sqrt t := by
    simpa only [Nat.cast_ofNat, show ((4:ℝ)+1/2)/2 = 9/4 by ring] using hpow 4
  have hscale : liScale n = (2*Real.pi/t)*N := by
    change Real.exp z / (Real.sqrt 2 * (n:ℝ)^(3/4:ℝ)) = _
    dsimp only [N]
    rw [hthree, hroot]
    field_simp
  have hd : liPoly n = 1-3/(8*z)-15/(128*z^2) := by
    change 1 - 3/(32*Real.pi)*t⁻¹ - 15/(2048*Real.pi^2)*t⁻¹^2 = _
    rw [hzdef]
    field_simp
    ring
  have hrep : c n / liScale n = (JBessel.poissonI₁ z + T)/N := by
    rw [hscale]
    have hr : c n = (2*Real.pi/t)*(JBessel.poissonI₁ z + T) := hR n hn
    rw [hr]
    field_simp
  have hm := JBessel.poissonI₁_normalized_error hz
  change |JBessel.poissonI₁ z/N - (1-3/(8*z)-15/(128*z^2))| ≤ _ at hm
  rw [← hd] at hm
  have hm' : |JBessel.poissonI₁ z/N - liPoly n| * t^3 ≤ (36/100000:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    have he : (315/(512*z^3))*t^3 = 315/(512*(4*Real.pi)^3) := by
      rw [hzdef]
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity)).2
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 12 by norm_num)
      (show 12 ≤ 4*Real.pi by linarith [Real.pi_gt_three]) 3
    linarith [show (12:ℝ)^3 = 1728 by norm_num]
  obtain ⟨hS, hsum⟩ := hA n hn
  have hT : |T| ≤ (z/2*Real.exp (z/2))*50 := (JBessel.radTail_bound hz.le hS hsum).2
  have ht' : |T/N| * t^3 ≤ (94/1000:ℝ) := by
    rw [abs_div, abs_of_pos hN]
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hN.le)
      (show 0 ≤ t^3 by positivity)
    refine h.trans ((le_of_eq ?_).trans (JBessel.rad_exponential_constant hnR).le)
    dsimp only [N]
    rw [div_div_eq_mul_div, hroot, hnine]
    have hex : Real.exp (z/2) / Real.exp z = Real.exp (-(2*Real.pi*t)) := by
      rw [← Real.exp_sub]
      congr 1
      rw [hzdef]
      ring
    rw [← hex]
    rw [hzdef]
    field_simp
    ring
  have htot : |(JBessel.poissonI₁ z+T)/N-liPoly n| * t^3 ≤ (95/1000:ℝ) := by
    rw [add_div, show JBessel.poissonI₁ z/N + T/N - liPoly n =
      (JBessel.poissonI₁ z/N-liPoly n) + T/N by ring]
    have hb := mul_le_mul_of_nonneg_right (abs_add_le (JBessel.poissonI₁ z/N-liPoly n) (T/N))
      (show 0 ≤ t^3 by positivity)
    nlinarith only [hb, hm', ht']
  rw [hrep]
  exact (le_div_iff₀ (show 0 < t^3 by positivity)).2 htot

#print axioms twoTerm_of_rademacher
end JTwoTerm

namespace OMA.S_oeis_a000521
open PowerSeries
local notation "PS" => PowerSeries ℤ

private def jetAt (v : List ℤ) (i : ℕ) : ℤ := (v[i]?).getD 0
private def Conv (v w z : List ℤ) : Prop :=
  ∀ i : Fin 9, (∑ p ∈ Finset.antidiagonal i.val, jetAt v p.1 * jetAt w p.2) = jetAt z i.val
private noncomputable def js (v : List ℤ) : PS := PowerSeries.mk (jetAt v)

private theorem jet_mul {f g : PS} {v w z : List ℤ}
    (hf : Agree 8 f (js v)) (hg : Agree 8 g (js w)) (h : Conv v w z) :
    Agree 8 (f*g) (js z) := by
  intro i hi
  rw [agree_mul hf hg i hi, coeff_mul]
  simpa only [js, coeff_mk] using h ⟨i, by omega⟩

private theorem jet_rfl (v : List ℤ) : Agree 8 (js v) (js v) := fun _ _ => rfl

private theorem jet_pow24 {f : PS} {v v2 v4 v8 v16 vz : List ℤ}
    (h : Agree 8 f (js v)) (c2 : Conv v v v2) (c4 : Conv v2 v2 v4)
    (c8 : Conv v4 v4 v8) (c16 : Conv v8 v8 v16) (cz : Conv v16 v8 vz) :
    Agree 8 (f^24) (js vz) := by
  have h2 : Agree 8 (f^2) (js v2) := by simpa only [pow_two] using jet_mul h h c2
  have h4 : Agree 8 (f^4) (js v4) := by
    rw [show (4:ℕ)=2+2 by decide, pow_add]
    exact jet_mul h2 h2 c4
  have h8 : Agree 8 (f^8) (js v8) := by
    rw [show (8:ℕ)=4+4 by decide, pow_add]
    exact jet_mul h4 h4 c8
  have h16 : Agree 8 (f^16) (js v16) := by
    rw [show (16:ℕ)=8+8 by decide, pow_add]
    exact jet_mul h8 h8 c16
  rw [show (24:ℕ)=16+8 by decide, pow_add]
  exact jet_mul h16 h8 cz

private theorem fac_jet (k : ℕ) {v : List ℤ}
    (h : ∀ i : Fin 9, (if i.val = 0 then (1:ℤ) else 0) -
        (if i.val = k+1 then 1 else 0) = jetAt v i.val) :
    Agree 8 (fac k) (js v) := by
  intro i hi
  rw [fac, map_sub, coeff_one, coeff_X_pow, js, coeff_mk]
  exact h ⟨i, by omega⟩

private theorem e_jet {v : List ℤ}
    (h : ∀ i : Fin 9, (if i.val = 0 then (1:ℤ) else
       240 * (ArithmeticFunction.sigma 3 i.val : ℤ)) = jetAt v i.val) :
    Agree 8 E4 (js v) := by
  intro i hi
  simpa only [E4, js, coeff_mk] using h ⟨i, by omega⟩

private theorem one_jet : Agree 8 (1 : PS) (js [1,0,0,0,0,0,0,0,0]) := by
  intro i hi
  rw [coeff_one, js, coeff_mk]
  interval_cases i <;> decide

private theorem Agree.trans8 {f g h : PS} (h1 : Agree 8 f g) (h2 : Agree 8 g h) :
    Agree 8 f h := fun _ hi => (h1 _ hi).trans (h2 _ hi)

private theorem Agree.symm8 {f g : PS} (h : Agree 8 f g) : Agree 8 g f :=
  fun _ hi => (h _ hi).symm

private theorem fac0_verified : Agree 8 ((fac 0)^24) (js [1,-24,276,-2024,10626,-42504,134596,-346104,735471]) := by
  refine jet_pow24 (v := [1,-1,0,0,0,0,0,0,0]) (v2 := [1,-2,1,0,0,0,0,0,0]) (v4 := [1,-4,6,-4,1,0,0,0,0])
    (v8 := [1,-8,28,-56,70,-56,28,-8,1]) (v16 := [1,-16,120,-560,1820,-4368,8008,-11440,12870]) (fac_jet 0 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den1_verified :
    Agree 8 (∏ i ∈ Finset.range 1, fac i ^ 24) (js [1,-24,276,-2024,10626,-42504,134596,-346104,735471]) := by
  rw [show (1:ℕ) = 0+1 by decide, Finset.prod_range_succ]
  rw [Finset.prod_range_zero]
  exact jet_mul one_jet fac0_verified (by unfold Conv; decide +kernel)

private theorem fac1_verified : Agree 8 ((fac 1)^24) (js [1,0,-24,0,276,0,-2024,0,10626]) := by
  refine jet_pow24 (v := [1,0,-1,0,0,0,0,0,0]) (v2 := [1,0,-2,0,1,0,0,0,0]) (v4 := [1,0,-4,0,6,0,-4,0,1])
    (v8 := [1,0,-8,0,28,0,-56,0,70]) (v16 := [1,0,-16,0,120,0,-560,0,1820]) (fac_jet 1 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den2_verified :
    Agree 8 (∏ i ∈ Finset.range 2, fac i ^ 24) (js [1,-24,252,-1448,4278,-552,-46276,163944,-110055]) := by
  rw [show (2:ℕ) = 1+1 by decide, Finset.prod_range_succ]
  exact jet_mul den1_verified fac1_verified (by unfold Conv; decide +kernel)

private theorem fac2_verified : Agree 8 ((fac 2)^24) (js [1,0,0,-24,0,0,276,0,0]) := by
  refine jet_pow24 (v := [1,0,0,-1,0,0,0,0,0]) (v2 := [1,0,0,-2,0,0,1,0,0]) (v4 := [1,0,0,-4,0,0,6,0,0])
    (v8 := [1,0,0,-8,0,0,28,0,0]) (v16 := [1,0,0,-16,0,0,120,0,0]) (fac_jet 2 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den3_verified :
    Agree 8 (∏ i ∈ Finset.range 3, fac i ^ 24) (js [1,-24,252,-1472,4854,-6600,-11248,54648,-27255]) := by
  rw [show (3:ℕ) = 2+1 by decide, Finset.prod_range_succ]
  exact jet_mul den2_verified fac2_verified (by unfold Conv; decide +kernel)

private theorem fac3_verified : Agree 8 ((fac 3)^24) (js [1,0,0,0,-24,0,0,0,276]) := by
  refine jet_pow24 (v := [1,0,0,0,-1,0,0,0,0]) (v2 := [1,0,0,0,-2,0,0,0,1]) (v4 := [1,0,0,0,-4,0,0,0,6])
    (v8 := [1,0,0,0,-8,0,0,0,28]) (v16 := [1,0,0,0,-16,0,0,0,120]) (fac_jet 3 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den4_verified :
    Agree 8 (∏ i ∈ Finset.range 4, fac i ^ 24) (js [1,-24,252,-1472,4830,-6024,-17296,89976,-143475]) := by
  rw [show (4:ℕ) = 3+1 by decide, Finset.prod_range_succ]
  exact jet_mul den3_verified fac3_verified (by unfold Conv; decide +kernel)

private theorem fac4_verified : Agree 8 ((fac 4)^24) (js [1,0,0,0,0,-24,0,0,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,-1,0,0,0]) (v2 := [1,0,0,0,0,-2,0,0,0]) (v4 := [1,0,0,0,0,-4,0,0,0])
    (v8 := [1,0,0,0,0,-8,0,0,0]) (v16 := [1,0,0,0,0,-16,0,0,0]) (fac_jet 4 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den5_verified :
    Agree 8 (∏ i ∈ Finset.range 5, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16720,83928,-108147]) := by
  rw [show (5:ℕ) = 4+1 by decide, Finset.prod_range_succ]
  exact jet_mul den4_verified fac4_verified (by unfold Conv; decide +kernel)

private theorem fac5_verified : Agree 8 ((fac 5)^24) (js [1,0,0,0,0,0,-24,0,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,-1,0,0]) (v2 := [1,0,0,0,0,0,-2,0,0]) (v4 := [1,0,0,0,0,0,-4,0,0])
    (v8 := [1,0,0,0,0,0,-8,0,0]) (v16 := [1,0,0,0,0,0,-16,0,0]) (fac_jet 5 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den6_verified :
    Agree 8 (∏ i ∈ Finset.range 6, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84504,-114195]) := by
  rw [show (6:ℕ) = 5+1 by decide, Finset.prod_range_succ]
  exact jet_mul den5_verified fac5_verified (by unfold Conv; decide +kernel)

private theorem fac6_verified : Agree 8 ((fac 6)^24) (js [1,0,0,0,0,0,0,-24,0]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,0,-1,0]) (v2 := [1,0,0,0,0,0,0,-2,0]) (v4 := [1,0,0,0,0,0,0,-4,0])
    (v8 := [1,0,0,0,0,0,0,-8,0]) (v16 := [1,0,0,0,0,0,0,-16,0]) (fac_jet 6 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den7_verified :
    Agree 8 (∏ i ∈ Finset.range 7, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113619]) := by
  rw [show (7:ℕ) = 6+1 by decide, Finset.prod_range_succ]
  exact jet_mul den6_verified fac6_verified (by unfold Conv; decide +kernel)

private theorem fac7_verified : Agree 8 ((fac 7)^24) (js [1,0,0,0,0,0,0,0,-24]) := by
  refine jet_pow24 (v := [1,0,0,0,0,0,0,0,-1]) (v2 := [1,0,0,0,0,0,0,0,-2]) (v4 := [1,0,0,0,0,0,0,0,-4])
    (v8 := [1,0,0,0,0,0,0,0,-8]) (v16 := [1,0,0,0,0,0,0,0,-16]) (fac_jet 7 ?_) ?_ ?_ ?_ ?_ ?_
  all_goals
    try unfold Conv
    decide +kernel

private theorem den8_verified :
    Agree 8 (∏ i ∈ Finset.range 8, fac i ^ 24) (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113643]) := by
  rw [show (8:ℕ) = 7+1 by decide, Finset.prod_range_succ]
  exact jet_mul den7_verified fac7_verified (by unfold Conv; decide +kernel)


private theorem E_verified : Agree 8 E4 (js [1,240,2160,6720,17520,30240,60480,82560,140400]) :=
  e_jet (by decide +kernel)
private theorem E_sq_verified : Agree 8 (E4*E4) (js [1,480,61920,1050240,7926240,37500480,135480960,395301120,1014559200]) :=
  jet_mul E_verified E_verified (by unfold Conv; decide +kernel)
private theorem E_cube_verified : Agree 8 (E4^3) (js [1,720,179280,16954560,396974160,4632858720,34413301440,187477879680,814940600400]) := by
  rw [show (3:ℕ)=2+1 by decide, pow_succ, pow_two]
  exact jet_mul E_sq_verified E_verified (by unfold Conv; decide +kernel)

private def expected : List ℤ := [1,744,196884,21493760,864299970,20245856256,333202640600,4252023300096,44656994071935]

private theorem qj_jet_verified : Agree 8 qj (js expected) := by
  have hD : Agree 8 D (js [1,-24,252,-1472,4830,-6048,-16744,84480,-113643]) :=
    (def_den_agree 8).trans8 den8_verified
  have h : Agree 8 (js expected * D) (E4^3) := by
    apply (jet_mul (jet_rfl expected) hD ?_).trans8 E_cube_verified.symm8
    unfold Conv expected
    decide +kernel
  have he := agree_mul h (show Agree 8 (invOfUnit D 1) (invOfUnit D 1) from fun _ _ => rfl)
  rw [mul_assoc, mul_invOfUnit _ _ (by simpa using ccD_pos), mul_one] at he
  exact he.symm8

theorem first_eight_j_coefficients (i : ℕ) (hi : i ≤ 7) :
    a i = jetAt expected (i+1) := by
  unfold a
  simpa only [js, coeff_mk] using qj_jet_verified (i+1) (by omega)

theorem a_log_concave_initial (i : ℕ) (hi : 1 ≤ i) (h6 : i ≤ 6) :
    a (i - 1) * a (i + 1) < a i ^ 2 := by
  rw [first_eight_j_coefficients (i-1) (by omega),
    first_eight_j_coefficients (i+1) (by omega), first_eight_j_coefficients i (by omega)]
  interval_cases i <;> decide +kernel

#print axioms first_eight_j_coefficients
#print axioms a_log_concave_initial
end OMA.S_oeis_a000521

namespace OMA.S_oeis_a000521

theorem a_strict_log_concave_of_rademacher {A : ℕ → ℕ → ℝ}
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ)) A)
    (hA : JTwoTerm.KloostermanBudget A) {n : ℕ} (hn : 1 ≤ n) :
    a (n - 1) * a (n + 1) < a n ^ 2 := by
  exact_mod_cast (JTwoTerm.strict_log_concave_of_twoTerm
    (c := fun i => (a i : ℝ)) (fun i => by exact_mod_cast a_positive i)
    (JTwoTerm.twoTerm_of_rademacher hR hA)
    (fun i hi h6 => by exact_mod_cast a_log_concave_initial i hi h6) hn)

theorem a_ratio_strict_decreasing_of_rademacher {A : ℕ → ℕ → ℝ}
    (hR : JTwoTerm.RademacherRepresentation (fun n => (a n : ℝ)) A)
    (hA : JTwoTerm.KloostermanBudget A) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  have hp (i : ℕ) : 0 < (a i : ℚ) := by exact_mod_cast a_positive i
  apply (div_lt_div_iff₀ (hp _) (hp _)).2
  have h := a_strict_log_concave_of_rademacher hR hA (n := n+1) (by omega)
  rw [show n+1-1 = n by omega] at h
  exact_mod_cast (show a (n+2) * a n < a (n+1)*a (n+1) by
    simpa only [pow_two, mul_comm] using h)

#check a_strict_log_concave_of_rademacher
#print axioms a_strict_log_concave_of_rademacher
#print axioms a_ratio_strict_decreasing_of_rademacher
end OMA.S_oeis_a000521
end VerifiedBounds


open scoped BigOperators
namespace OMA.S_oeis_a000521

theorem a_rademacherRepresentation :
    VerifiedBounds.JTwoTerm.RademacherRepresentation (fun n => (a n:ℝ))
      JKloosterman.rademacherKloosterman := by
  intro n hn
  let c : ℝ := 2*Real.pi/Real.sqrt (n:ℝ)
  let z : ℝ := VerifiedBounds.JTwoTerm.radZ n
  let A := JKloosterman.rademacherKloosterman n
  let F (j : ℕ) := A (j+1)*besselTerm n j
  let T (j : ℕ) := VerifiedBounds.JBessel.radTerm A z j
  have ha (k : ℕ) (hk : 0 < k) : |A k| ≤ 2*(k.divisors.card:ℝ)*(k:ℝ)^(3/4:ℝ) :=
    JKloosterman.rademacherKloosterman_bound n k hk
  have hA := JDivisor.weighted_budget (A := A) (fun k hk => ha k (by omega))
  have hz : 0 ≤ z := by unfold z VerifiedBounds.JTwoTerm.radZ; positivity
  have hT : Summable T := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, T] using (VerifiedBounds.JBessel.radTail_bound hz hA.1 hA.2).1
  have e (j : ℕ) : F (j+1) = c*T j := by
    unfold F T c z besselTerm VerifiedBounds.JBessel.radTerm VerifiedBounds.JTwoTerm.radZ
    simp only [Nat.cast_add, add_assoc, show (1:ℕ)+1=2 by decide]
    rw [show ∀ x, VerifiedBounds.JBessel.poissonI₁ x = JBessel.poissonI₁ x from fun _ => rfl]
    have hn0 : 0 < n := by omega
    have hr : 0 < Real.sqrt (n:ℝ) := by positivity
    field_simp
    ring
  have hF : Summable F := (summable_nat_add_iff 1).1 (by simpa only [e] using hT.mul_left c)
  have he : F 0 = c*VerifiedBounds.JBessel.poissonI₁ z := by
    have H : A 1 = 1 := by
      unfold A JKloosterman.rademacherKloosterman
      rw [dif_neg (by decide : (1:ℕ) ≠ 0)]
      change (JKloosterman.kloosterman (-1:ZMod 1) (n:ZMod 1)).re = 1
      rw [JKloosterman.kloosterman_one, Complex.one_re]
    unfold F besselTerm c z VerifiedBounds.JTwoTerm.radZ
    rw [show ∀ x, VerifiedBounds.JBessel.poissonI₁ x = JBessel.poissonI₁ x from fun _ => rfl]
    norm_num [H]
  change (a n:ℝ) = c*(VerifiedBounds.JBessel.poissonI₁ z+∑' j,T j)
  calc
    _ = ∑' j, F j := a_rademacher_real (by omega)
    _ = F 0 + ∑' j, F (j+1) := by simpa only [Finset.sum_range_one] using (hF.sum_add_tsum_nat_add 1).symm
    _ = _ := by simp only [he,e,tsum_mul_left,mul_add]

private theorem classical_budget :
    VerifiedBounds.JTwoTerm.KloostermanBudget JKloosterman.rademacherKloosterman := by
  intro n _
  obtain ⟨hs,hb⟩ := JDivisor.weighted_budget
    (A := JKloosterman.rademacherKloosterman n)
    (fun k hk => JKloosterman.rademacherKloosterman_bound n k (by omega))
  exact ⟨hs,hb.trans (by norm_num)⟩

theorem a_strict_log_concave {n : ℕ} (hn : 1 ≤ n) :
    a (n - 1) * a (n + 1) < a n ^ 2 :=
  VerifiedBounds.OMA.S_oeis_a000521.a_strict_log_concave_of_rademacher
    a_rademacherRepresentation classical_budget hn

theorem a_ratio_strict_decreasing (n : ℕ) :
    (a (n + 2):ℚ)/a (n + 1) < (a (n + 1):ℚ)/a n :=
  VerifiedBounds.OMA.S_oeis_a000521.a_ratio_strict_decreasing_of_rademacher
    a_rademacherRepresentation classical_budget n

#print axioms a_rademacherRepresentation
#print axioms a_strict_log_concave
#print axioms a_ratio_strict_decreasing
end OMA.S_oeis_a000521
