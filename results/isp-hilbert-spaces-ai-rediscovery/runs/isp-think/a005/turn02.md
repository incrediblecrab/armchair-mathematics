```lean
set_option maxHeartbeats 2000000 in
theorem invariant_of_bilateral_hankel_filters
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u : ℤ → H) (f : ℤ → H →L[ℂ] ℂ) (m : ℤ → ℂ)
    (hu : ∀ i, T (u i) = u (i + 1))
    (hpair : ∀ i j, f j (u i) = m (i + j))
    (a b : ℤ → ℂ)
    (ha : Summable (fun i => ‖a i • u i‖))
    (hb : Summable (fun j => ‖b j • f j‖))
    (hx : (∑' i, a i • u i) ≠ 0)
    (hg : (∑' j, b j • f j) ≠ 0)
    (hcancel : ∀ l : ℤ, HasSum (fun i => a i * b (l - i)) 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  classical
  let x := ∑' i, a i • u i
  let g := ∑' j, b j • f j
  have mul_sum (s t : ℤ → ℝ) (hs : Summable s) (ht : Summable t)
      (hs₀ : ∀ i, 0 ≤ s i) (ht₀ : ∀ j, 0 ≤ t j) :
      Summable (fun p : ℤ × ℤ => s p.1 * t p.2) := by
    have hnn (p : ℤ × ℤ) : 0 ≤ s p.1 * t p.2 := mul_nonneg (hs₀ _) (ht₀ _)
    apply (summable_prod_of_nonneg hnn).mpr
    constructor
    · intro i
      first | exact ht.mul_left (s i) | exact hs.mul_right (t i)
    · first
      | simpa only [tsum_mul_left] using hs.mul_right (∑' j, t j)
      | simpa only [tsum_mul_right] using ht.mul_left (∑' i, s i)
  have hab := mul_sum (fun i => ‖a i • u i‖) (fun j => ‖b j • f j‖)
    ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have powers (k : ℕ) : ∃ A : H →L[ℂ] H,
      (∀ y, A y = ((T : H → H)^[k]) y) ∧ ∀ i : ℤ, A (u i) = u (i + k) := by
    induction k with
    | zero =>
      exact ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, fun i => by simp⟩
    | succ k ih =>
      obtain ⟨A, hA, hU⟩ := ih
      refine ⟨T.comp A, fun y => ?_, fun i => ?_⟩
      · change T (A y) = _
        rw [hA, Function.iterate_succ_apply']
      · change T (A (u i)) = _
        rw [hU, hu]
        congr 1 <;> omega
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := by
        rintro ⟨l, i⟩
        change (i + (l - i), i) = (l, i)
        congr 1 <;> omega
      right_inv := by
        rintro ⟨i, j⟩
        change (i, i + j - i) = (i, j)
        congr 1 <;> omega }
  have hle : orbitClosure T x ≤ LinearMap.ker g.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T x _ g.isClosed_ker
    intro k
    obtain ⟨A, hA, hU⟩ := powers k
    let d (p : ℤ × ℤ) := (b p.2 • f p.2) (A (a p.1 • u p.1))
    have hd (i j : ℤ) : d (i, j) = a i * b j * m (i + j + k) := by
      change b j * f j (A (a i • u i)) = _
      simp only [map_smul, smul_eq_mul, hU, hpair]
      rw [show i + (k : ℤ) + j = i + j + k by abel]
      ring
    have hs : Summable d := by
      apply Summable.of_norm_bounded (hab.mul_left ‖A‖)
      rintro ⟨i, j⟩
      calc
        ‖d (i, j)‖ ≤ ‖b j • f j‖ * ‖A (a i • u i)‖ := (b j • f j).le_opNorm _
        _ ≤ ‖b j • f j‖ * (‖A‖ * ‖a i • u i‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * (‖a i • u i‖ * ‖b j • f j‖) := by ring
    have hval : (∑' p, d p) = g (A x) := calc
      _ = ∑' i : ℤ, ∑' j : ℤ, d (i, j) := by
        first | exact hs.tsum_prod' | exact hs.tsum_prod
      _ = ∑' i : ℤ, g (A (a i • u i)) := by
        apply tsum_congr
        intro i
        exact ((ContinuousLinearMap.apply ℂ ℂ (A (a i • u i))).map_tsum hb.of_norm).symm
      _ = _ := ((g.comp A).map_tsum ha.of_norm).symm
    have hse : Summable (fun q => d (e q)) := e.summable_iff.mpr hs
    change g (((T : H → H)^[k]) x) = 0
    rw [← hA x, ← hval]
    calc
      _ = ∑' q, d (e q) := (e.tsum_eq d).symm
      _ = ∑' l : ℤ, ∑' i : ℤ, d (e (l, i)) := by
        first | exact hse.tsum_prod' | exact hse.tsum_prod
      _ = ∑' _l : ℤ, (0 : ℂ) := by
        apply tsum_congr
        intro l
        change (∑' i : ℤ, d (i, l - i)) = 0
        simp_rw [hd, show ∀ i : ℤ, i + (l - i) = l by intro i; omega]
        simpa only [zero_mul] using ((hcancel l).mul_right (m (l + k))).tsum_eq
      _ = 0 := by simp
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨x, hx, fun htop => hg ?_⟩
  change g = 0
  apply ContinuousLinearMap.ext
  intro y
  exact hle (show y ∈ orbitClosure T x by rw [htop]; trivial)
```
