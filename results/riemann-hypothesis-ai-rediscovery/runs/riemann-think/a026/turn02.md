```lean
open MeasureTheory
open scoped BigOperators

noncomputable def binaryFitKernel (x y : ℝ) : ℝ :=
  (min x y)^2 * (1 - max x y)^2 *
    (3 * max x y - min x y - 2*x*y) / 6

set_option maxHeartbeats 2000000 in
theorem binary_affine_hinge_energy {ι : Type*} (S : Finset ι)
    (t w a b : ι → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1) :
    (∫ u in (0 : ℝ)..1,
      (∑ i ∈ S, (w i * max (u - t i) 0 + a i + b i * u))^2) =
      (∑ i ∈ S, (a i + b i / 2 + w i * (1 - t i)^2 / 2))^2 +
      (∑ i ∈ S, (b i + w i * (1 + 2*t i) * (1 - t i)^2))^2 / 12 +
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * binaryFitKernel (t i) (t j) := by
  classical
  let F (i : ι) (u : ℝ) := w i * max (u - t i) 0 + a i + b i * u
  let M (i : ι) := a i + b i / 2 + w i * (1 - t i)^2 / 2
  let B (i : ι) := b i + w i * (1 + 2*t i) * (1 - t i)^2
  have hc (i : ι) : Continuous (F i) := by
    dsimp [F]
    fun_prop
  let Q (l r A B' C D : ℝ) :=
    A*C*(r-l) + (A*D+B'*C)*(r^2-l^2)/2 + B'*D*(r^3-l^3)/3
  have IQ (l r A B' C D : ℝ) :
      (∫ u in l..r, (A + B'*u)*(C + D*u)) = Q l r A B' C D := by
    let G (u : ℝ) := A*C*u + ((A*D+B'*C)/2)*u^2 + (B'*D/3)*u^3
    have hd (u : ℝ) : HasDerivAt G ((A + B'*u)*(C + D*u)) u := by
      have H := ((((hasDerivAt_id u).const_mul (A*C)).add
        (((hasDerivAt_id u).pow 2).const_mul ((A*D+B'*C)/2))).add
        (((hasDerivAt_id u).pow 3).const_mul (B'*D/3)))
      convert H using 1 <;> (try funext v) <;>
        norm_num [G, Pi.add_apply, id_eq] <;> ring
    calc
      _ = G r - G l := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hd u)
        ((show Continuous (fun u : ℝ => (A + B'*u)*(C + D*u)) by
          fun_prop).intervalIntegrable _ _)
      _ = _ := by dsimp only [G, Q]; ring
  have pair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      (∫ u in (0 : ℝ)..1, F i u * F j u) =
        M i * M j + B i * B j / 12 + w i * w j * binaryFitKernel (t i) (t j) := by
    obtain ⟨hil, hiu⟩ := ht i hi
    obtain ⟨hjl, hju⟩ := ht j hj
    have hI (p q : ℝ) :
        IntervalIntegrable (fun u => F i u * F j u) volume p q :=
      ((hc i).mul (hc j)).intervalIntegrable _ _
    have cut (p q : ℝ) :
        (∫ u in (0 : ℝ)..1, F i u * F j u) =
          ((∫ u in (0 : ℝ)..p, F i u * F j u) +
            (∫ u in p..q, F i u * F j u)) +
            (∫ u in q..1, F i u * F j u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hI 0 p) (hI p q),
        intervalIntegral.integral_add_adjacent_intervals (hI 0 q) (hI q 1)]
    have seg (l r : ℝ) (e f : Bool) (hlr : l ≤ r)
        (he : if e then t i ≤ l else r ≤ t i)
        (hf : if f then t j ≤ l else r ≤ t j) :
        (∫ u in l..r, F i u * F j u) =
          Q l r (if e then a i - w i*t i else a i) (if e then b i + w i else b i)
            (if f then a j - w j*t j else a j) (if f then b j + w j else b j) := by
      rw [← IQ]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hlr] at hu
      obtain ⟨hlu, hur⟩ := hu
      have piece (p v A D : ℝ) (on : Bool)
          (h : if on then p ≤ l else r ≤ p) :
          v * max (u - p) 0 + A + D*u =
            (if on then A - v*p else A) + (if on then D + v else D)*u := by
        cases on with
        | false =>
          change r ≤ p at h
          change v * max (u - p) 0 + A + D*u = A + D*u
          rw [max_eq_right (sub_nonpos.mpr (le_trans hur h))] <;> ring
        | true =>
          change p ≤ l at h
          change v * max (u - p) 0 + A + D*u = (A - v*p) + (D + v)*u
          rw [max_eq_left (sub_nonneg.mpr (le_trans h hlu))] <;> ring
      exact congrArg₂ (fun x y : ℝ => x * y)
        (piece (t i) (w i) (a i) (b i) e he)
        (piece (t j) (w j) (a j) (b j) f hf)
    rcases le_total (t i) (t j) with h | h
    · rw [cut (t i) (t j),
        seg 0 (t i) false false hil (by simp) (by simpa using h),
        seg (t i) (t j) true false h (by simp) (by simp),
        seg (t j) 1 true true hju (by simpa using h) (by simp)]
      simp [Q, M, B, binaryFitKernel, min_eq_left h, max_eq_right h] <;> ring
    · rw [cut (t j) (t i),
        seg 0 (t j) false false hjl (by simpa using h) (by simp),
        seg (t j) (t i) false true h (by simp) (by simp),
        seg (t i) 1 true true hiu (by simp) (by simpa using h)]
      simp [Q, M, B, binaryFitKernel, min_eq_right h, max_eq_left h] <;> ring
  have sumint (T : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
      (∫ u in (0 : ℝ)..1, ∑ i ∈ T, g i u) =
        ∑ i ∈ T, (∫ u in (0 : ℝ)..1, g i u) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add ((hg i).intervalIntegrable _ _)
        ((show Continuous (fun u => ∑ j ∈ T, g j u) by fun_prop).intervalIntegrable _ _), ih]
  calc
    _ = ∫ u in (0 : ℝ)..1, ∑ i ∈ S, ∑ j ∈ S, F i u * F j u := by
      apply intervalIntegral.integral_congr
      intro u _
      change (∑ i ∈ S, F i u)^2 = _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ S, ∑ j ∈ S, (∫ u in (0 : ℝ)..1, F i u * F j u) := by
      rw [sumint S (fun i u => ∑ j ∈ S, F i u * F j u) (fun i => by fun_prop)]
      exact Finset.sum_congr rfl (fun i _ =>
        sumint S (fun j u => F i u * F j u) (fun j => (hc i).mul (hc j)))
    _ = _ := by
      change _ = (∑ i ∈ S, M i)^2 + (∑ i ∈ S, B i)^2 / 12 +
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * binaryFitKernel (t i) (t j)
      simp only [pow_two, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
      rw [pair i hi j hj] <;> ring
```
