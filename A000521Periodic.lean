import Mathlib

/-! A finite recurrence over a finite field gives eventual periodicity. -/

namespace A000521Periodic
open PowerSeries

private theorem finite_state {K : Type*} [Finite K] (s : ℕ → K) (B : ℕ)
    (step : ∀ a b, B < a → B < b →
      (∀ j, 1 ≤ j → j ≤ B → s (a-j) = s (b-j)) → s a = s b) :
    ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N, s (n+L) = s n := by
  let state (n : ℕ) (i : Fin (B+1)) := s (B+1+n+i.val)
  have next (a b : ℕ) (he : state a = state b) : state (a+1) = state (b+1) := by
    funext i
    by_cases hi : i.val+1 < B+1
    · have h := congrFun he ⟨i.val+1,hi⟩
      change s (B+1+(a+1)+i.val) = s (B+1+(b+1)+i.val)
      simpa only [state, Nat.add_assoc, Nat.add_comm 1 i.val] using h
    · have hi' : i.val = B := by omega
      change s (B+1+(a+1)+i.val) = s (B+1+(b+1)+i.val)
      apply step _ _ (by omega) (by omega)
      intro j hj hj'
      let k : Fin (B+1) := ⟨B+1-j, by omega⟩
      have h := congrFun he k
      change s (B+1+a+(B+1-j)) = s (B+1+b+(B+1-j)) at h
      rw [show B+1+(a+1)+i.val-j = B+1+a+(B+1-j) by omega,
        show B+1+(b+1)+i.val-j = B+1+b+(B+1-j) by omega]
      exact h
  have coll : ∃ t u : ℕ, t < u ∧ state t = state u := by
    obtain ⟨t,u,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite state
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨t,u,h,he⟩
    · exact ⟨u,t,h,he.symm⟩
  obtain ⟨t,u,htu,he⟩ := coll
  have hstate (d : ℕ) : state (t+d) = state (u+d) := by
    induction d with
    | zero => simpa only [Nat.add_zero] using he
    | succ d ih => exact next _ _ ih
  refine ⟨B+1+t,u-t,by omega,?_⟩
  intro n hn
  obtain ⟨d,rfl⟩ : ∃ d, n = B+1+t+d := ⟨n-(B+1+t),by omega⟩
  have h := congrFun (hstate d) (0 : Fin (B+1))
  change s (B+1+(t+d)+0) = s (B+1+(u+d)+0) at h
  rw [show B+1+t+d+(u-t) = B+1+(u+d)+0 by omega,
    show B+1+t+d = B+1+(t+d)+0 by omega]
  exact h.symm

theorem coeff_periodic {K : Type*} [Field K] [Finite K] (Q S : PowerSeries K) (B : ℕ)
    (hQ : ∀ n > B, coeff n Q = 0)
    (hzero : coeff 0 Q ≠ 0)
    (hprod : ∀ n > B, coeff n (Q*S) = 0) :
    ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N, coeff (n+L) S = coeff n S := by
  have hrec (n : ℕ) (hn : B < n) :
      coeff 0 Q * coeff n S +
        ∑ i ∈ Finset.range B, coeff (i+1) Q * coeff (n-(i+1)) S = 0 := by
    have H := hprod n hn
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H
    change (∑ k ∈ Finset.range (n+1), coeff k Q * coeff (n-k) S) = 0 at H
    calc
      _ = ∑ i ∈ Finset.range (B+1), coeff i Q * coeff (n-i) S := by
        simpa only [Nat.sub_zero, add_comm] using
          (Finset.sum_range_succ' (fun i => coeff i Q * coeff (n-i) S) B).symm
      _ = ∑ i ∈ Finset.range (n+1), coeff i Q * coeff (n-i) S := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        have hI : B < i := by
          simp only [Finset.mem_range] at hi
          omega
        rw [hQ i hI, zero_mul]
      _ = 0 := H
  apply finite_state (fun n => coeff n S) B
  intro a b ha hb h
  have ha' := hrec a ha
  have hb' := hrec b hb
  have hs : (∑ i ∈ Finset.range B, coeff (i+1) Q * coeff (a-(i+1)) S) =
      ∑ i ∈ Finset.range B, coeff (i+1) Q * coeff (b-(i+1)) S := by
    apply Finset.sum_congr rfl
    intro i hi
    have hI := Finset.mem_range.mp hi
    rw [h (i+1) (by omega) (by omega)]
  rw [hs] at ha'
  apply mul_left_cancel₀ hzero
  exact add_right_cancel (ha'.trans hb'.symm)

#print axioms coeff_periodic
end A000521Periodic
