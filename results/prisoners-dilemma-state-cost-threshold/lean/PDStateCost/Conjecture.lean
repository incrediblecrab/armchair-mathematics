import PDStateCost.Equilibria

/-! # Proposition 4 and the conjecture λ₄ = max{λ₂, λ_alt} -/

open Finset

namespace PDStateCost

theorem winAvg_add (w₁ w₂ : ℕ → ℝ) (m p : ℕ) :
    winAvg w₁ m p + winAvg w₂ m p = winAvg (fun t => w₁ t + w₂ t) m p := by
  unfold winAvg
  rw [Finset.sum_add_distrib, add_div]

/-- Above every `g(N)`, no positive-cost Nash equilibrium yields `(R, R)`: the necessity half of
Proposition 4, proved here directly (the paper uses Theorem 1* of Abreu and Rubinstein). -/
theorem no_RR {G : Game} (hG : G.Regular) {c : ℝ} (hc : 0 < c)
    (hg : ∀ N : ℕ, 1 ≤ N → g G N < c) {M₁ M₂ : Machine} (hNE : IsNE G c M₁ M₂) :
    profile G M₁ M₂ ≠ (G.R, G.R) := by
  have hG' := hG
  obtain ⟨hRT, hPR, hSP, hTS, hreg⟩ := hG'
  obtain ⟨h1, h2⟩ := isNE_iff.mp hNE
  have hs : M₁.size = M₂.size := le_antisymm (h1.size_le hc) (h2.size_le hc)
  have hpos : 1 ≤ M₂.size := Fintype.card_pos_iff.mpr ⟨M₂.init⟩
  intro hRR
  have p1 : payoff₁ G M₁ M₂ = G.R := congrArg Prod.fst hRR
  have p2 : payoff₂ G M₁ M₂ = G.R := congrArg Prod.snd hRR
  by_cases hk : M₂.size = 1
  · have hk1 : M₁.size = 1 := hs.trans hk
    have e1 : payoff₁ G M₁ M₂ = G.u (M₁.out M₁.init) (M₂.out M₂.init) := payoff_one_one hk1 hk
    have d1 := h1.payoff_le hc.le (constM .D) (by rw [constM_size, hk1])
    have f1 : payoff₁ G (constM .D) M₂ = G.u .D (M₂.out M₂.init) :=
      payoff_one_one (constM_size _) hk
    rw [e1, f1] at d1
    rw [e1] at p1
    generalize M₁.out M₁.init = a1 at d1 p1
    generalize M₂.out M₂.init = a2 at d1 p1
    cases a1 <;> cases a2 <;> simp only [Game.u] at d1 p1 <;> linarith
  · have hk2 : 2 ≤ M₂.size := by omega
    obtain ⟨m, hm⟩ := recurrent_comp hG hc h1 hs hk2 hg
    obtain ⟨m0, p, hp, hper⟩ := exists_run_period M₁ M₂
    have hper' : ∀ t, max m m0 ≤ t → run M₁ M₂ (t + p) = run M₁ M₂ t :=
      fun t ht => hper t (le_trans (le_max_right _ _) ht)
    have q1 := payoff₁_eq (sper_stream₁ (G := G) hp hper')
    have q2 := payoff₂_eq (sper_stream₂ (G := G) hp hper')
    have hconst : ∀ j, stream₁ G M₁ M₂ (max m m0 + j) + stream₂ G M₁ M₂ (max m m0 + j)
        = G.T + G.S := by
      intro j
      have hne := hm (max m m0 + j) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      simp only [stream₁, stream₂]
      generalize M₁.out (run M₁ M₂ (max m m0 + j)).1 = a at hne ⊢
      generalize M₂.out (run M₁ M₂ (max m m0 + j)).2 = b at hne ⊢
      cases a <;> cases b <;> simp only [Game.u, ne_eq, not_true_eq_false] at hne ⊢ <;> ring
    have hsum : winAvg (stream₁ G M₁ M₂) (max m m0) p + winAvg (stream₂ G M₁ M₂) (max m m0) p
        = G.T + G.S := by
      rw [winAvg_add]
      unfold winAvg
      simp only [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [← q1, ← q2, p1, p2] at hsum
    linarith

theorem lam2_pos (G : Game) (hG : G.Regular) : 0 < lam2 G := by
  have hbdd : BddAbove (Set.range fun N : ℕ => g G (N + 1)) :=
    ⟨G.R - G.P, by rintro _ ⟨N, rfl⟩; exact g_le G hG N⟩
  obtain ⟨hRT, hPR, -, -, -⟩ := hG
  obtain ⟨n, hn⟩ := exists_nat_gt ((G.T - G.R) / (G.R - G.P))
  rw [div_lt_iff₀ (by linarith)] at hn
  have hgpos : 0 < g G (n + 1) := by
    unfold g
    push_cast
    apply div_pos _ (by positivity)
    nlinarith
  exact lt_of_lt_of_le hgpos (le_ciSup hbdd n)

theorem lam2sup_set_le (G : Game) (hG : G.Regular) :
    ∀ c ∈ {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ = (G.R, G.R)},
      c ≤ lam2 G := by
  rintro c ⟨-, M₁, M₂, hNE, hRR⟩
  by_contra h
  have hlt : lam2 G < c := not_le.mp h
  have hbdd : BddAbove (Set.range fun N : ℕ => g G (N + 1)) :=
    ⟨G.R - G.P, by rintro _ ⟨N, rfl⟩; exact g_le G hG N⟩
  have hc : 0 < c := lt_trans (lam2_pos G hG) hlt
  have hg : ∀ N : ℕ, 1 ≤ N → g G N < c := by
    intro N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact lt_of_le_of_lt (le_ciSup hbdd n) hlt
  exact no_RR hG hc hg hNE hRR

/-- Proposition 4: the paper's `λ₂ = sup{λ ≥ 0 : an NE yields (R, R)}` equals `max_N g(N)`. -/
theorem prop4 (G : Game) (hG : G.Regular) : lam2sup G = lam2 G := by
  apply le_antisymm
  · exact Real.sSup_le (lam2sup_set_le G hG) (lam2_pos G hG).le
  · unfold lam2sup
    apply ciSup_le
    intro N
    by_cases h : g G (N + 1) < 0
    · exact le_trans h.le (Real.sSup_nonneg (fun x hx => hx.1))
    · have hN := pw_NE hG (N + 1) (by omega) (not_lt.mp h)
      apply le_csSup ⟨lam2 G, lam2sup_set_le G hG⟩
      exact ⟨not_lt.mp h, pwM (N + 1), pwM (N + 1), hN.1, hN.2⟩

theorem lam4_set_bdd (G : Game) (hG : G.Regular) :
    BddAbove {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧
      profile G M₁ M₂ ≠ (G.P, G.P)} :=
  ⟨max (lam2 G) (lamAlt G), by
    rintro c ⟨-, M₁, M₂, hNE, hne⟩
    by_contra h
    exact hne (upper_bound G hG c (not_le.mp h) M₁ M₂ hNE)⟩

/-- The second conjecture of Section 5: `λ₄ = max{λ₂, λ_alt}` in the regular regime. -/
theorem conjecture : Conjecture := by
  intro G hG
  rw [prop4 G hG]
  apply le_antisymm (lam4_bound G hG)
  have hb := lam4_set_bdd G hG
  have hA := lamAlt_eq G hG
  have hG' := hG
  obtain ⟨hRT, hPR, hSP, hTS, hreg⟩ := hG'
  have halt : lamAlt G ≤ lam4 G := by
    have h := alt_NE hG
    unfold lam4
    apply le_csSup hb
    refine ⟨by rw [hA]; linarith, altM .C, altM .D, h.1, ?_⟩
    rw [h.2]
    intro h'
    have := congrArg Prod.fst h'
    dsimp only at this
    linarith
  apply max_le _ halt
  apply ciSup_le
  intro N
  by_cases h : g G (N + 1) < 0
  · exact le_trans h.le (le_trans (by rw [hA]; linarith) halt)
  · have hN := pw_NE hG (N + 1) (by omega) (not_lt.mp h)
    unfold lam4
    apply le_csSup hb
    refine ⟨not_lt.mp h, pwM (N + 1), pwM (N + 1), hN.1, ?_⟩
    rw [hN.2]
    intro h'
    have := congrArg Prod.fst h'
    dsimp only at this
    linarith

end PDStateCost
