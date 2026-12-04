```lean
theorem integer_wall_menu_exact_cover
    {ι : Type*} [Fintype ι]
    (a b g k lo hi : ι → ℤ) (body : Finset ι)
    {m : ℕ} (pieces : Fin m → Finset (Finset ι))
    (K : Set Space) (C : Fin m → Cylinder) :
    let L (i : ι) (p : Fin 3 → ℝ) :=
      (a i : ℝ) * p 0 + (b i : ℝ) * p 1 + (g i : ℝ) * p 2
    let cross (i j : ι) : Fin 3 → ℤ :=
      ![b i * g j - g i * b j, g i * a j - a i * g j, a i * b j - b i * a j]
    let D (i j h : ι) :=
      a h * cross i j 0 + b h * cross i j 1 + g h * cross i j 2
    let probe (i j h : ι) (s t u : ℤ) : Space :=
      WithLp.toLp 2 (fun r : Fin 3 =>
        ((s * cross j h r + t * cross h i r + u * cross i j r : ℤ) : ℝ) /
          (D i j h : ℝ))
    (∀ r : Fin 3, ∃ i : ι, ∀ p : Fin 3 → ℝ, L i p = p r) →
    (∀ x : Space, x ∈ K ↔ ∀ n ∈ body, L n (fun r => x r) ≤ k n) →
    (∀ x ∈ K, ∀ n : ι,
      (lo n : ℝ) ≤ L n (fun r => x r) ∧ L n (fun r => x r) ≤ hi n) →
    (∀ x ∈ K, ∀ l : Fin m, x ∈ (C l).carrier ↔
      ∃ s ∈ pieces l, ∀ n ∈ s, (k n : ℝ) < L n (fun r => x r)) →
    (Covers K C ↔
      ∀ i j h : ι, 0 < D i j h →
      ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo h) (hi h),
        probe i j h s t u ∈ K → ∃ l : Fin m, probe i j h s t u ∈ (C l).carrier) := by
  classical
  intro L cross D probe hcoord hbody hbounds hpieces
  constructor
  · intro hc i j h hd s hs t ht u hu hx
    exact hc _ hx
  intro test x hx
  let B (n : ι) : ℤ := ⌈L n (fun r => x r)⌉
  have hB (n : ι) : B n ∈ Icc (lo n) (hi n) := by
    constructor
    · have H : (lo n : ℝ) ≤ (B n : ℝ) :=
        (hbounds x hx n).1.trans (Int.le_ceil _)
      exact_mod_cast H
    · exact Int.ceil_le.mpr (hbounds x hx n).2
  -- Move to the first blocking integer wall, retaining all walls parallel to the move.
  have move (p v : Fin 3 → ℝ)
      (hp : ∀ n, L n p ≤ (B n : ℝ)) (hv : ∃ n, 0 < L n v) :
      ∃ q : Fin 3 → ℝ, (∀ n, L n q ≤ (B n : ℝ)) ∧
        ∃ i, 0 < L i v ∧ L i q = (B i : ℝ) ∧
          ∀ j, L j v = 0 → L j q = L j p := by
    let S := Finset.univ.filter (fun n : ι => 0 < L n v)
    let time (n : ι) := ((B n : ℝ) - L n p) / L n v
    obtain ⟨n, hn⟩ := hv
    have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S time ⟨n, hnS⟩
    have hi' : 0 < L i v := (Finset.mem_filter.mp hiS).2
    have ht : 0 ≤ time i := div_nonneg (sub_nonneg.mpr (hp i)) hi'.le
    let q (r : Fin 3) := p r + time i * v r
    have he (j : ι) : L j q = L j p + time i * L j v := by
      dsimp only [L, q]
      ring
    refine ⟨q, ?_, i, hi', ?_, ?_⟩
    · intro j
      rw [he]
      by_cases hj : 0 < L j v
      · have hs : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hle : time i * L j v ≤ (B j : ℝ) - L j p :=
          (le_div_iff₀ hj).mp (hmin j hs)
        linarith only [hle]
      · linarith only [hp j, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)]
    · have HH : time i * L i v = (B i : ℝ) - L i p := div_mul_cancel₀ _ hi'.ne'
      rw [he, HH]
      ring
    · intro j hj
      simp [he, hj]
  obtain ⟨ix, hix⟩ := hcoord 0
  obtain ⟨iy, hiy⟩ := hcoord 1
  obtain ⟨iz, hiz⟩ := hcoord 2
  obtain ⟨p, hp, i, hpos, ei, _⟩ :=
    move (fun r => x r) ![1, 0, 0] (fun n => Int.le_ceil _)
      ⟨ix, by rw [hix] <;> norm_num⟩
  have ha : 0 < (a i : ℝ) := by simpa [L] using hpos
  let v : Fin 3 → ℝ := ![-(b i : ℝ), (a i : ℝ), 0]
  obtain ⟨q, hq, j, hj, ej, keep⟩ :=
    move p v hp ⟨iy, by rw [hiy]; exact ha⟩
  have eqi : L i q = (B i : ℝ) :=
    (keep i (by simp [L, v] <;> ring)).trans ei
  let w (r : Fin 3) : ℝ := cross i j r
  have hw : 0 < L iz w := by
    rw [hiz]
    change 0 < ((a i * b j - b i * a j : ℤ) : ℝ)
    push_cast
    simp [L, v] at hj
    nlinarith only [hj]
  obtain ⟨z, hz, h, hh, E₃, lastKeep⟩ := move q w hq ⟨iz, hw⟩
  have E₁ : L i z = (B i : ℝ) :=
    (lastKeep i (by simp [L, w, cross] <;> push_cast <;> ring)).trans eqi
  have E₂ : L j z = (B j : ℝ) :=
    (lastKeep j (by simp [L, w, cross] <;> push_cast <;> ring)).trans ej
  have hd : (0 : ℝ) < (D i j h : ℝ) := by
    dsimp only [D]
    push_cast
    exact hh
  have hd' : 0 < D i j h := by exact_mod_cast hd
  let y := probe i j h (B i) (B j) (B h)
  have heq (r : Fin 3) : y r = z r := by
    change ((B i * cross j h r + B j * cross h i r + B h * cross i j r : ℤ) : ℝ) /
      (D i j h : ℝ) = z r
    apply (div_eq_iff hd.ne').mpr
    fin_cases r <;> simp [cross, D] <;> push_cast <;>
      rw [← E₁, ← E₂, ← E₃] <;> simp [L] <;> ring
  -- Every closed integer halfspace containing x still contains the probe.
  have transfer (n : ι) (hn : L n (fun r => x r) ≤ (k n : ℝ)) :
      L n (fun r => y r) ≤ (k n : ℝ) := by
    have hfun : (fun r => y r) = z := funext heq
    rw [hfun]
    have H : B n ≤ k n := Int.ceil_le.mpr hn
    exact (hz n).trans (by exact_mod_cast H)
  have hy : y ∈ K := (hbody y).mpr fun n hn => transfer n ((hbody x).mp hx n hn)
  obtain ⟨l, hl⟩ := test i j h hd' (B i) (hB i) (B j) (hB j) (B h) (hB h) hy
  obtain ⟨s, hs, hsy⟩ := (hpieces y hy l).mp hl
  refine ⟨l, (hpieces x hx l).mpr ⟨s, hs, ?_⟩⟩
  intro n hn
  exact lt_of_not_ge fun H => (not_lt_of_ge (transfer n H)) (hsy n hn)
```
