```lean
structure GlueRay (a b : ℝ → ℝ) where
  top : ℝ → ℝ
  cont : Continuous top
  anti : Antitone top
  unbounded : ∀ M : ℝ, ∃ s, M ≤ top s
  root : ∀ s, b (top s) + s * a (top s) = 0
  above : ∀ s r, top s < r → 0 < b r + s * a r

theorem glue_pos_above_of_no_root {f : ℝ → ℝ} (hf : Continuous f)
    (htail : ∃ M : ℝ, ∀ u > M, 0 < f u) {r : ℝ}
    (hn : ∀ u > r, f u ≠ 0) : ∀ u > r, 0 < f u := by
  intro u hu
  by_contra! h
  obtain ⟨M, hM⟩ := htail
  let w := max u M + 1
  have huw : u ≤ w := by dsimp [w]; linarith only [le_max_left u M]
  have hMw : M < w := by dsimp [w]; linarith only [le_max_right u M]
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc huw hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f u) (f w) from ⟨h, (hM w hMw).le⟩)
  exact hn v (hu.trans_le hv.1) he

theorem glueRay_of_marked_pencil_section {V : Type*}
    (a b : ℝ → ℝ) (Q : ℝ → Polynomial ℝ) (h A E : V → ℝ) (L : ℝ≥0)
    (heval : ∀ s r, (Q s).eval r = b r + s * a r)
    (htail : ∀ s, ∃ M : ℝ, ∀ u > M, 0 < (Q s).eval u)
    (hA : ∀ v, 0 ≤ A v) (hAE : ∀ v, A v ≤ (L : ℝ) * E v)
    (hmark : ∃ v, 0 < A v)
    (hsection : ∀ s r : ℝ, (∀ u > r, (Q s).eval u ≠ 0) ↔
      ∀ v, 0 ≤ h v + s * A v + r * E v) :
    ∃ F : GlueRay a b, LipschitzWith L F.top ∧
      ∀ s r, F.top s ≤ r ↔ ∀ v, 0 ≤ h v + s * A v + r * E v := by
  classical
  obtain ⟨v₀, ha₀⟩ := hmark
  have he₀ : 0 < E v₀ := by
    by_contra! he
    exact ha₀.not_ge ((hAE v₀).trans (mul_nonpos_of_nonneg_of_nonpos L.property he))
  have hmax (s : ℝ) : ∃ r, (Q s).eval r = 0 ∧ ∀ u > r, 0 < (Q s).eval u := by
    obtain ⟨M, hM⟩ := htail s
    have hne : Q s ≠ 0 := by
      intro hz
      have hh := hM (M + 1) (by linarith)
      simp [hz] at hh
    let R := (Q s).roots.toFinset
    have hmem (u : ℝ) : u ∈ R ↔ (Q s).eval u = 0 := by
      simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    have hnR : R.Nonempty := by
      by_contra hh
      let r := (-(h v₀ + s * A v₀) - 1) / E v₀
      have hfree : ∀ u > r, (Q s).eval u ≠ 0 :=
        fun u _ he => hh ⟨u, (hmem u).2 he⟩
      have hp := (hsection s r).1 hfree v₀
      dsimp [r] at hp
      rw [div_mul_cancel₀ _ he₀.ne'] at hp
      linarith
    refine ⟨R.max' hnR, (hmem _).1 (R.max'_mem hnR), ?_⟩
    apply glue_pos_above_of_no_root (Q s).continuous (htail s)
    intro u hu he
    exact hu.not_ge (R.le_max' u ((hmem u).2 he))
  choose top hroot habove using hmax
  have hcut (s r : ℝ) : top s ≤ r ↔ ∀ v, 0 ≤ h v + s * A v + r * E v := by
    rw [← hsection s r]
    constructor
    · exact fun hr u hu => (habove s u (hr.trans_lt hu)).ne'
    · exact fun hh => le_of_not_gt (fun hu => hh _ hu (hroot s))
  have base (s : ℝ) := (hcut s (top s)).1 le_rfl
  have hanti : Antitone top := by
    intro s t hst
    apply (hcut t _).2
    intro v
    nlinarith only [base s v, mul_nonneg (sub_nonneg.mpr hst) (hA v)]
  have move (s t : ℝ) : top t ≤ top s + (L : ℝ) * |s - t| := by
    apply (hcut t _).2
    intro v
    nlinarith only [base s v, mul_le_mul_of_nonneg_right (le_abs_self (s - t)) (hA v),
      mul_le_mul_of_nonneg_left (hAE v) (abs_nonneg (s - t))]
  have hlip : LipschitzWith L top := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have hm := move t s
    rw [abs_sub_comm t s] at hm
    constructor <;> linarith only [move s t, hm]
  have hunb (M : ℝ) : ∃ s, M ≤ top s := by
    let s := (-(h v₀ + M * E v₀) - 1) / A v₀
    refine ⟨s, le_of_lt (lt_of_not_ge ?_)⟩
    intro he
    have hp := (hcut s M).1 he v₀
    dsimp [s] at hp
    rw [div_mul_cancel₀ _ ha₀.ne'] at hp
    linarith
  refine ⟨⟨top, hlip.continuous, hanti, hunb, ?_, ?_⟩, hlip, hcut⟩
  · intro s
    exact (heval s _).symm.trans (hroot s)
  · intro s r hr
    rw [← heval s r]
    exact habove s r hr
```
