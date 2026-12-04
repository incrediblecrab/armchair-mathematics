import PDStateCost.Endgame

/-! # The main theorems -/

open Finset

namespace PDStateCost


theorem upper_bound_aux (G : Game) (hG : G.Regular) (c : ℝ) (hc1 : (G.T - G.R) / 2 < c)
    (hg : ∀ N : ℕ, 1 ≤ N → g G N < c) (M₁ M₂ : Machine) (hNE : IsNE G c M₁ M₂) :
    profile G M₁ M₂ = (G.P, G.P) := by
  have hG' := hG
  obtain ⟨hRT, hPR, hSP, hTS, hreg⟩ := hG'
  have hc : 0 < c := by linarith
  obtain ⟨h1, h2⟩ := isNE_iff.mp hNE
  have hs : M₁.size = M₂.size := le_antisymm (h1.size_le hc) (h2.size_le hc)
  have hpos : 1 ≤ M₂.size := Fintype.card_pos_iff.mpr ⟨M₂.init⟩
  by_cases hk : M₂.size = 1
  · have hk1 : M₁.size = 1 := hs.trans hk
    have e1 : payoff₁ G M₁ M₂ = G.u (M₁.out M₁.init) (M₂.out M₂.init) := payoff_one_one hk1 hk
    have e2 : payoff₁ G M₂ M₁ = G.u (M₂.out M₂.init) (M₁.out M₁.init) := payoff_one_one hk hk1
    have d1 := h1.payoff_le hc.le (constM .D) (by rw [constM_size, hk1])
    have d2 := h2.payoff_le hc.le (constM .D) (by rw [constM_size, hk])
    have f1 : payoff₁ G (constM .D) M₂ = G.u .D (M₂.out M₂.init) :=
      payoff_one_one (constM_size _) hk
    have f2 : payoff₁ G (constM .D) M₁ = G.u .D (M₁.out M₁.init) :=
      payoff_one_one (constM_size _) hk1
    rw [e1, f1] at d1
    rw [e2, f2] at d2
    have key : M₁.out M₁.init = .D ∧ M₂.out M₂.init = .D := by
      generalize M₁.out M₁.init = a1 at d1 d2 ⊢
      generalize M₂.out M₂.init = a2 at d1 d2 ⊢
      cases a1 <;> cases a2 <;> simp only [Game.u] at d1 d2 <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)
    have p1 : payoff₁ G M₁ M₂ = G.P := by rw [e1, key.1, key.2]; rfl
    have p2 : payoff₂ G M₁ M₂ = G.P := by rw [← payoff₁_swap, e2, key.1, key.2]; rfl
    simp [profile, p1, p2]
  · have hk2 : 2 ≤ M₂.size := by omega
    exfalso
    have hcomp := recurrent_comp hG hc h1 hs hk2 hg
    have hfl2 := h2.floor (by linarith)
    obtain ⟨yC, yD, o1, o2, t1, t2, hk3, hv⟩ := alternation hG hc hc1 hg h1 hs hk2 hfl2 hcomp
    have e1 := endgame hG hc hc1 h1 hs hk2 hk3 hv yC yD o1 o2 t1 t2
    have hcomp' : ∃ m, ∀ t, m ≤ t → M₂.out (run M₂ M₁ t).1 ≠ M₁.out (run M₂ M₁ t).2 := by
      obtain ⟨m, hm⟩ := hcomp
      exact ⟨m, fun t ht => by
        rw [run_swap]; simp only [Prod.fst_swap, Prod.snd_swap]; exact (hm t ht).symm⟩
    have hfl1 := h1.floor (by linarith)
    have hs' : M₂.size = M₁.size := hs.symm
    have hk2' : 2 ≤ M₁.size := hs ▸ hk2
    obtain ⟨xC, xD, o1', o2', t1', t2', hk3', hv'⟩ :=
      alternation hG hc hc1 hg h2 hs' hk2' hfl1 hcomp'
    have e2 := endgame hG hc hc1 h2 hs' hk2' hk3' hv' xC xD o1' o2' t1' t2'
    have hrun : ∀ t, run M₁ M₂ t = (M₁.init, M₂.init) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [run_succ, ih]
        show (M₁.trans M₁.init (M₂.out M₂.init), M₂.trans M₂.init (M₁.out M₁.init)) = _
        rw [e1.1, e2.1, e2.2, e1.2]
    have hst : ∀ t, stream₁ G M₁ M₂ t = G.P := by
      intro t
      simp only [stream₁, hrun t, e1.1, e2.1]
      rfl
    have hP : payoff₁ G M₁ M₂ = G.P :=
      le_antisymm (payoff₁_le fun t => (hst t).le) (le_payoff₁ fun t => (hst t).ge)
    rw [hP] at hv
    linarith

theorem g_le (G : Game) (hG : G.Regular) (N : ℕ) : g G (N + 1) ≤ G.R - G.P := by
  obtain ⟨hRT, hPR, -, -, -⟩ := hG
  unfold g
  push_cast
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg ((N : ℝ) + 1)) (sub_nonneg.2 hPR.le)]

theorem lamAlt_eq (G : Game) (hG : G.Regular) : lamAlt G = (G.T - G.R) / 2 := by
  obtain ⟨-, -, -, -, h5⟩ := hG
  unfold lamAlt
  exact min_eq_left (by linarith)

theorem upper_bound : UpperBound := by
  intro G hG c hc M₁ M₂ hNE
  have hbdd : BddAbove (Set.range fun N : ℕ => g G (N + 1)) :=
    ⟨G.R - G.P, by rintro _ ⟨N, rfl⟩; exact g_le G hG N⟩
  apply upper_bound_aux G hG c
  · have := lt_of_le_of_lt (le_max_right _ _) hc
    rwa [lamAlt_eq G hG] at this
  · intro N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h1 : g G (n + 1) ≤ lam2 G := le_ciSup hbdd n
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_max_left _ _) hc)
  · exact hNE

theorem lam4_bound : Lam4Bound := by
  intro G hG
  apply Real.sSup_le
  · rintro c ⟨-, M₁, M₂, hNE, hne⟩
    by_contra h
    exact hne (upper_bound G hG c (not_le.mp h) M₁ M₂ hNE)
  · have h := lamAlt_eq G hG
    obtain ⟨hRT, -, -, -, -⟩ := hG
    exact le_trans (by rw [h]; linarith) (le_max_right _ _)

end PDStateCost
