import PDStateCost.Positional

/-! # Closed-walk decomposition and Lemma 1 -/

open Finset

namespace PDStateCost


theorem sum_shift_periodicC (f : ℕ → ℝ) (L : ℕ) (hf : ∀ t, f (t + L) = f t) (a : ℕ) :
    ∑ j ∈ range L, f (a + j) = ∑ j ∈ range L, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    cases L with
    | zero => simp
    | succ L =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => f (a + j))]
      have h1 : f (a + 1 + L) = f (a + 0) := by
        rw [show a + 1 + L = a + (L + 1) by omega, hf, Nat.add_zero]
      rw [h1]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega

theorem cw_e_modC {B : Machine} (W : CWalk B) (t : ℕ) : W.e (t % W.L) = W.e t := by
  have key : ∀ q r, W.e (r + W.L * q) = W.e r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, W.per, ih]
  conv_rhs => rw [← Nat.mod_add_div t W.L]
  exact (key _ _).symm

theorem succ_mod_cases (j L : ℕ) (hL : 0 < L) :
    (j % L + 1 < L ∧ (j + 1) % L = j % L + 1) ∨ (j % L + 1 = L ∧ (j + 1) % L = 0) := by
  have hr := Nat.mod_lt j hL
  have hj : j + 1 = (j % L + 1) + L * (j / L) := by
    have := Nat.mod_add_div j L
    omega
  rw [hj, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (j % L + 1) L with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have h' : j % L + 1 = L := by omega
    exact Or.inr ⟨h', by rw [h', Nat.mod_self]⟩

/-- The closed sub-walk of `W` of length `L'` starting at index `a`. -/
def cwSub {B : Machine} (W : CWalk B) (a L' : ℕ) (hL' : 0 < L')
    (hclose : (W.e (a + L')).1 = (W.e a).1) : CWalk B where
  L := L'
  pos := hL'
  e j := W.e (a + j % L')
  per j := by
    show W.e (a + (j + L') % L') = W.e (a + j % L')
    rw [Nat.add_mod_right]
  chain j := by
    show B.trans (W.e (a + j % L')).1 (W.e (a + j % L')).2 = (W.e (a + (j + 1) % L')).1
    rcases succ_mod_cases j L' hL' with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2, W.chain, Nat.add_assoc]
    · rw [h2, W.chain, Nat.add_assoc, h1, hclose]
      rfl

theorem cwSub_wt {B : Machine} (G : Game) (W : CWalk B) (a L' : ℕ) (hL' : 0 < L')
    (hclose : (W.e (a + L')).1 = (W.e a).1) :
    (cwSub W a L' hL' hclose).wt G =
      ∑ j ∈ range L', G.u (W.e (a + j)).2 (B.out (W.e (a + j)).1) := by
  unfold CWalk.wt
  apply Finset.sum_congr rfl
  intro j hj
  have : j % L' = j := Nat.mod_eq_of_lt (Finset.mem_range.mp hj)
  show G.u (W.e (a + j % L')).2 (B.out (W.e (a + j % L')).1) = _
  rw [this]

theorem cw_bound {B : Machine} (G : Game) (v : ℝ)
    (H : ∀ W : CWalk B, W.Simple → (∀ t, Reach B (W.e t).1) → W.wt G ≤ W.L * v) :
    ∀ W : CWalk B, (∀ t, Reach B (W.e t).1) →
      W.wt G ≤ W.L * v ∧
      (W.wt G = W.L * v → ∀ t, ∃ W' : CWalk B, W'.Simple ∧ (∀ s, Reach B (W'.e s).1) ∧
          W'.wt G = W'.L * v ∧ ∃ s, W'.e s = W.e t) := by
  suffices key : ∀ n, ∀ W : CWalk B, W.L = n → (∀ t, Reach B (W.e t).1) →
      W.wt G ≤ W.L * v ∧
      (W.wt G = W.L * v → ∀ t, ∃ W' : CWalk B, W'.Simple ∧ (∀ s, Reach B (W'.e s).1) ∧
          W'.wt G = W'.L * v ∧ ∃ s, W'.e s = W.e t) by
    intro W hr
    exact key _ W rfl hr
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro W hn hr
  by_cases hs : W.Simple
  · exact ⟨H W hs hr, fun heq t => ⟨W, hs, hr, heq, t, rfl⟩⟩
  -- a repeated vertex `s < t < W.L`
  have hrep : ∃ s t, s < t ∧ t < W.L ∧ (W.e s).1 = (W.e t).1 := by
    unfold CWalk.Simple at hs
    push Not at hs
    obtain ⟨s, t, hs1, ht1, hst, hne⟩ := hs
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨s, t, h, ht1, hst⟩
    · exact ⟨t, s, h, hs1, hst.symm⟩
  obtain ⟨s, t, hst, htL, hv⟩ := hrep
  have hd : 0 < t - s := by omega
  have hL2 : 0 < W.L - (t - s) := by omega
  have hc1 : (W.e (s + (t - s))).1 = (W.e s).1 := by
    rw [show s + (t - s) = t by omega]
    exact hv.symm
  have hc2 : (W.e (t + (W.L - (t - s)))).1 = (W.e t).1 := by
    rw [show t + (W.L - (t - s)) = s + W.L by omega, W.per]
    exact hv
  set W1 := cwSub W s (t - s) hd hc1 with hW1
  set W2 := cwSub W t (W.L - (t - s)) hL2 hc2 with hW2
  have hr1 : ∀ j, Reach B (W1.e j).1 := fun j => hr _
  have hr2 : ∀ j, Reach B (W2.e j).1 := fun j => hr _
  have hW1L : W1.L = t - s := rfl
  have hW2L : W2.L = W.L - (t - s) := rfl
  obtain ⟨b1, e1⟩ := ih (t - s) (by omega) W1 hW1L hr1
  obtain ⟨b2, e2⟩ := ih (W.L - (t - s)) (by omega) W2 hW2L hr2
  -- weights add up
  have hwper : ∀ j, (fun j => G.u (W.e j).2 (B.out (W.e j).1)) (j + W.L) =
      (fun j => G.u (W.e j).2 (B.out (W.e j).1)) j := by
    intro j
    simp only [W.per]
  have hsum : W.wt G = W1.wt G + W2.wt G := by
    have h0 := sum_shift_periodicC (fun j => G.u (W.e j).2 (B.out (W.e j).1)) W.L hwper s
    have hsplit : W.L = (t - s) + (W.L - (t - s)) := by omega
    have h3 := Finset.sum_range_add (fun j => G.u (W.e (s + j)).2 (B.out (W.e (s + j)).1))
      (t - s) (W.L - (t - s))
    rw [← hsplit] at h3
    rw [hW1, hW2, cwSub_wt, cwSub_wt]
    unfold CWalk.wt
    rw [← h0, h3]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show s + (t - s + j) = t + j by omega]
  have hLc : (W.L : ℝ) * v = (W1.L : ℝ) * v + (W2.L : ℝ) * v := by
    rw [hW1L, hW2L, ← add_mul]
    congr 1
    rw [← Nat.cast_add]
    congr 1
    omega
  refine ⟨by rw [hsum, hLc]; linarith, ?_⟩
  intro heq t'
  have heq1 : W1.wt G = W1.L * v := by linarith
  have heq2 : W2.wt G = W2.L * v := by linarith
  have hmod := cw_e_modC W t'
  have hrlt : t' % W.L < W.L := Nat.mod_lt _ W.pos
  rw [← hmod]
  set r := t' % W.L with hr_def
  by_cases h1 : s ≤ r ∧ r < t
  · obtain ⟨W', h1', h2', h3', s', hs'⟩ := e1 heq1 (r - s)
    refine ⟨W', h1', h2', h3', s', ?_⟩
    rw [hs']
    show W.e (s + (r - s) % (t - s)) = W.e r
    rw [Nat.mod_eq_of_lt (by omega), show s + (r - s) = r by omega]
  · by_cases h2 : t ≤ r
    · obtain ⟨W', h1', h2', h3', s', hs'⟩ := e2 heq2 (r - t)
      refine ⟨W', h1', h2', h3', s', ?_⟩
      rw [hs']
      show W.e (t + (r - t) % (W.L - (t - s))) = W.e r
      rw [Nat.mod_eq_of_lt (by omega), show t + (r - t) = r by omega]
    · have hrs : r < s := by omega
      obtain ⟨W', h1', h2', h3', s', hs'⟩ := e2 heq2 (r + W.L - t)
      refine ⟨W', h1', h2', h3', s', ?_⟩
      rw [hs']
      show W.e (t + (r + W.L - t) % (W.L - (t - s))) = W.e r
      rw [Nat.mod_eq_of_lt (by omega), show t + (r + W.L - t) = r + W.L by omega, W.per]

theorem play_walk (G : Game) (A B : Machine) : ∃ (W : CWalk B) (m : ℕ),
    (∀ t, W.e t = ((run A B (m + t)).2, A.out (run A B (m + t)).1)) ∧
    (∀ t, Reach B (W.e t).1) ∧ payoff₁ G A B * W.L = W.wt G := by
  obtain ⟨m, p, hp, hper⟩ := exists_run_period A B
  have hreach : ∀ k, Reach B (run A B k).2 := by
    intro k
    induction k with
    | zero => exact Reach.init
    | succ k ih => exact Reach.step _ ih
  let W : CWalk B :=
    { L := p
      pos := hp
      e := fun t => ((run A B (m + t)).2, A.out (run A B (m + t)).1)
      per := by
        intro t
        show ((run A B (m + (t + p))).2, A.out (run A B (m + (t + p))).1) =
          ((run A B (m + t)).2, A.out (run A B (m + t)).1)
        rw [← Nat.add_assoc, hper (m + t) (by omega)]
      chain := by
        intro t
        rfl }
  refine ⟨W, m, fun t => rfl, fun t => hreach _, ?_⟩
  have hS : SPer (stream₁ G A B) m p := ⟨hp, fun t ht => by simp only [stream₁, hper t ht]⟩
  rw [payoff₁_eq hS]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  show (∑ j ∈ range p, stream₁ G A B (m + j)) / (p : ℝ) * (p : ℝ) =
    ∑ j ∈ range p, G.u (A.out (run A B (m + j)).1) (B.out (run A B (m + j)).2)
  rw [div_mul_cancel₀ _ hp0]
  rfl

/-- Lemma 1 (page 3): some positional (lasso) response, with at most `|B|` states, does at least
as well as any given response. -/
theorem lemma1 (G : Game) (A B : Machine) : ∃ pol : B.Q → Act,
    payoff₁ G A B ≤ payoff₁ G (posM B pol) B := by
  classical
  obtain ⟨pol₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (B.Q → Act))
    (fun pol => payoff₁ G (posM B pol) B) ⟨fun _ => Act.C, Finset.mem_univ _⟩
  refine ⟨pol₀, ?_⟩
  set v := payoff₁ G (posM B pol₀) B with hv
  have H : ∀ W : CWalk B, W.Simple → (∀ t, Reach B (W.e t).1) → W.wt G ≤ W.L * v := by
    intro W hs hr
    obtain ⟨pol, hpol, -⟩ := simple_realize G W hs hr
    have h1 : payoff₁ G (posM B pol) B ≤ v := hmax pol (Finset.mem_univ _)
    have hL : (0 : ℝ) ≤ W.L := Nat.cast_nonneg _
    rw [← hpol]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL]
  obtain ⟨W, m, -, hr, hpay⟩ := play_walk G A B
  have hb := (cw_bound G v H W hr).1
  have hL : (0 : ℝ) < W.L := by exact_mod_cast W.pos
  rw [← hpay] at hb
  nlinarith

end PDStateCost
