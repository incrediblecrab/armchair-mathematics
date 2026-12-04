import PDStateCost.Statement

/-! # Averages over the eventual cycle, symmetry, one-state machines -/

open Finset

namespace PDStateCost


theorem run_succ (M₁ M₂ : Machine) (t : ℕ) :
    run M₁ M₂ (t + 1) = (M₁.trans (run M₁ M₂ t).1 (M₂.out (run M₁ M₂ t).2),
      M₂.trans (run M₁ M₂ t).2 (M₁.out (run M₁ M₂ t).1)) := rfl

/-- Average of `w` over the window `[m, m + p)`. -/
noncomputable def winAvg (w : ℕ → ℝ) (m p : ℕ) : ℝ := (∑ j ∈ range p, w (m + j)) / p

/-- `w` is periodic with period `p > 0` from time `m` on. -/
def SPer (w : ℕ → ℝ) (m p : ℕ) : Prop := 0 < p ∧ ∀ t, m ≤ t → w (t + p) = w t

theorem sper_shift {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) {m' : ℕ} (hm : m ≤ m') :
    SPer w m' p :=
  ⟨h.1, fun t ht => h.2 t (le_trans hm ht)⟩

theorem sum_shift_one {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) :
    ∑ j ∈ range p, w (m + 1 + j) = ∑ j ∈ range p, w (m + j) := by
  have h1 := Finset.sum_range_succ (fun j => w (m + j)) p
  have h2 := Finset.sum_range_succ' (fun j => w (m + j)) p
  have hp : w (m + p) = w m := h.2 m le_rfl
  have e : ∀ j, m + 1 + j = m + (j + 1) := fun j => by omega
  simp only [e]
  simp only [Nat.add_zero] at h2
  linarith

theorem sum_shift {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) (n : ℕ) :
    ∑ j ∈ range p, w (m + n + j) = ∑ j ∈ range p, w (m + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have := sum_shift_one (sper_shift h (Nat.le_add_right m n))
    have e : ∀ j, m + (n + 1) + j = m + n + 1 + j := fun j => by omega
    simp only [e]
    exact this

theorem sum_mul_period {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) (k : ℕ) :
    ∑ j ∈ range (k * p), w (m + j) = k * ∑ j ∈ range p, w (m + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have := sum_shift h (k * p)
    have e : ∀ j, m + (k * p + j) = m + k * p + j := fun j => by omega
    simp only [e]
    rw [this]
    push_cast
    ring

theorem winAvg_shift {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) (n : ℕ) :
    winAvg w (m + n) p = winAvg w m p := by
  unfold winAvg
  rw [sum_shift h n]

theorem winAvg_mul {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) {k : ℕ} (hk : 0 < k) :
    winAvg w m (k * p) = winAvg w m p := by
  unfold winAvg
  rw [sum_mul_period h k]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  exact mul_div_mul_left _ _ hk'.ne'

theorem winAvg_to_max {w : ℕ → ℝ} {m p M : ℕ} (h : SPer w m p) (hM : m ≤ M) :
    winAvg w m p = winAvg w M p := by
  have := winAvg_shift h (M - m)
  rw [Nat.add_sub_cancel' hM] at this
  exact this.symm

theorem winAvg_unique {w : ℕ → ℝ} {m p m' p' : ℕ} (h : SPer w m p) (h' : SPer w m' p') :
    winAvg w m p = winAvg w m' p' := by
  have e1 : winAvg w m p = winAvg w (max m m') (p' * p) := by
    rw [winAvg_mul (sper_shift h (le_max_left m m')) h'.1]
    exact winAvg_to_max h (le_max_left m m')
  have e2 : winAvg w m' p' = winAvg w (max m m') (p * p') := by
    rw [winAvg_mul (sper_shift h' (le_max_right m m')) h.1]
    exact winAvg_to_max h' (le_max_right m m')
  rw [e1, e2, Nat.mul_comm]

theorem winAvg_le {w : ℕ → ℝ} {m p : ℕ} {c : ℝ} (h : SPer w m p) (hc : ∀ t, m ≤ t → w t ≤ c) :
    winAvg w m p ≤ c := by
  unfold winAvg
  have hp : (0 : ℝ) < p := by exact_mod_cast h.1
  rw [div_le_iff₀ hp]
  calc ∑ j ∈ range p, w (m + j) ≤ ∑ _j ∈ range p, c :=
        Finset.sum_le_sum (fun j _ => hc _ (Nat.le_add_right m j))
    _ = c * p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem le_winAvg {w : ℕ → ℝ} {m p : ℕ} {c : ℝ} (h : SPer w m p) (hc : ∀ t, m ≤ t → c ≤ w t) :
    c ≤ winAvg w m p := by
  unfold winAvg
  have hp : (0 : ℝ) < p := by exact_mod_cast h.1
  rw [le_div_iff₀ hp]
  calc c * p = ∑ _j ∈ range p, c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ range p, w (m + j) :=
        Finset.sum_le_sum (fun j _ => hc _ (Nat.le_add_right m j))

theorem run_periodic {M₁ M₂ : Machine} {m p : ℕ} (h : run M₁ M₂ (m + p) = run M₁ M₂ m) :
    ∀ t, m ≤ t → run M₁ M₂ (t + p) = run M₁ M₂ t := by
  intro t ht
  have := run_add_eq M₁ M₂ h (t - m)
  rw [show m + p + (t - m) = t + p by omega, show m + (t - m) = t by omega] at this
  exact this

theorem exists_run_period (M₁ M₂ : Machine) :
    ∃ m p, 0 < p ∧ ∀ t, m ≤ t → run M₁ M₂ (t + p) = run M₁ M₂ t := by
  obtain ⟨p, hp, h⟩ := exists_cycle M₁ M₂
  exact ⟨cycleStart M₁ M₂, p, hp, run_periodic h⟩

theorem sper_stream₁ {G : Game} {M₁ M₂ : Machine} {m p : ℕ} (hp : 0 < p)
    (h : ∀ t, m ≤ t → run M₁ M₂ (t + p) = run M₁ M₂ t) : SPer (stream₁ G M₁ M₂) m p :=
  ⟨hp, fun t ht => by simp only [stream₁, h t ht]⟩

theorem sper_stream₂ {G : Game} {M₁ M₂ : Machine} {m p : ℕ} (hp : 0 < p)
    (h : ∀ t, m ≤ t → run M₁ M₂ (t + p) = run M₁ M₂ t) : SPer (stream₂ G M₁ M₂) m p :=
  ⟨hp, fun t ht => by simp only [stream₂, h t ht]⟩

open Classical in
theorem cycle_period (M₁ M₂ : Machine) :
    0 < cycleLen M₁ M₂ ∧
      run M₁ M₂ (cycleStart M₁ M₂ + cycleLen M₁ M₂) = run M₁ M₂ (cycleStart M₁ M₂) := by
  unfold cycleLen
  exact Nat.find_spec (exists_cycle M₁ M₂)

theorem payoff₁_def (G : Game) (M₁ M₂ : Machine) :
    payoff₁ G M₁ M₂ = winAvg (stream₁ G M₁ M₂) (cycleStart M₁ M₂) (cycleLen M₁ M₂) := rfl

theorem payoff₂_def (G : Game) (M₁ M₂ : Machine) :
    payoff₂ G M₁ M₂ = winAvg (stream₂ G M₁ M₂) (cycleStart M₁ M₂) (cycleLen M₁ M₂) := rfl

theorem payoff₁_eq {G : Game} {M₁ M₂ : Machine} {m p : ℕ} (h : SPer (stream₁ G M₁ M₂) m p) :
    payoff₁ G M₁ M₂ = winAvg (stream₁ G M₁ M₂) m p := by
  obtain ⟨hp, hc⟩ := cycle_period M₁ M₂
  rw [payoff₁_def]
  exact winAvg_unique (sper_stream₁ hp (run_periodic hc)) h

theorem payoff₂_eq {G : Game} {M₁ M₂ : Machine} {m p : ℕ} (h : SPer (stream₂ G M₁ M₂) m p) :
    payoff₂ G M₁ M₂ = winAvg (stream₂ G M₁ M₂) m p := by
  obtain ⟨hp, hc⟩ := cycle_period M₁ M₂
  rw [payoff₂_def]
  exact winAvg_unique (sper_stream₂ hp (run_periodic hc)) h

theorem payoff₁_congr {G : Game} {A B A' B' : Machine} (t₀ : ℕ)
    (h : ∀ t, t₀ ≤ t → stream₁ G A B t = stream₁ G A' B' t) :
    payoff₁ G A B = payoff₁ G A' B' := by
  obtain ⟨m, p, hp, hper⟩ := exists_run_period A B
  have h1 : SPer (stream₁ G A B) m p := sper_stream₁ hp hper
  have h2 : SPer (stream₁ G A B) (max m t₀) p := sper_shift h1 (le_max_left _ _)
  have h3 : SPer (stream₁ G A' B') (max m t₀) p := ⟨hp, fun t ht => by
    have ht0 : t₀ ≤ t := le_trans (le_max_right m t₀) ht
    have ht1 : t₀ ≤ t + p := le_trans ht0 (Nat.le_add_right t p)
    rw [← h t ht0, ← h (t + p) ht1]
    exact h2.2 t ht⟩
  rw [payoff₁_eq h2, payoff₁_eq h3]
  unfold winAvg
  congr 1
  exact Finset.sum_congr rfl (fun j _ =>
    h _ (le_trans (le_max_right m t₀) (Nat.le_add_right _ j)))

theorem payoff₁_le {G : Game} {A B : Machine} {c : ℝ} (h : ∀ t, stream₁ G A B t ≤ c) :
    payoff₁ G A B ≤ c := by
  obtain ⟨m, p, hp, hper⟩ := exists_run_period A B
  have hs : SPer (stream₁ G A B) m p := sper_stream₁ hp hper
  rw [payoff₁_eq hs]
  exact winAvg_le hs (fun t _ => h t)

theorem le_payoff₁ {G : Game} {A B : Machine} {c : ℝ} (h : ∀ t, c ≤ stream₁ G A B t) :
    c ≤ payoff₁ G A B := by
  obtain ⟨m, p, hp, hper⟩ := exists_run_period A B
  have hs : SPer (stream₁ G A B) m p := sper_stream₁ hp hper
  rw [payoff₁_eq hs]
  exact le_winAvg hs (fun t _ => h t)

theorem run_swap (M₁ M₂ : Machine) (t : ℕ) : run M₂ M₁ t = (run M₁ M₂ t).swap := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, run_succ]
    rfl

theorem stream₁_swap (G : Game) (M₁ M₂ : Machine) : stream₁ G M₂ M₁ = stream₂ G M₁ M₂ := by
  funext t
  simp only [stream₁, stream₂, run_swap M₁ M₂ t, Prod.fst_swap, Prod.snd_swap]

theorem payoff₁_swap (G : Game) (M₁ M₂ : Machine) : payoff₁ G M₂ M₁ = payoff₂ G M₁ M₂ := by
  obtain ⟨m, p, hp, hper⟩ := exists_run_period M₁ M₂
  have h2 : SPer (stream₂ G M₁ M₂) m p := sper_stream₂ hp hper
  have h1 : SPer (stream₁ G M₂ M₁) m p := by rw [stream₁_swap]; exact h2
  rw [payoff₁_eq h1, payoff₂_eq h2, stream₁_swap]

/-- Player 1's best-response condition against a fixed opponent `B`. -/
def BR (G : Game) (c : ℝ) (A B : Machine) : Prop :=
  ∀ A' : Machine, payoff₁ G A' B - c * A'.size ≤ payoff₁ G A B - c * A.size

theorem isNE_iff {G : Game} {c : ℝ} {M₁ M₂ : Machine} :
    IsNE G c M₁ M₂ ↔ BR G c M₁ M₂ ∧ BR G c M₂ M₁ := by
  unfold IsNE BR utility₁ utility₂
  simp_rw [← payoff₁_swap]

/-- The one-state machine that always plays `a` (`M_C`, `M_D` on page 2). -/
def constM (a : Act) : Machine where
  Q := Unit
  init := ()
  out _ := a
  trans _ _ := ()

theorem constM_size (a : Act) : (constM a).size = 1 := by
  rfl

theorem run_constM_snd (a : Act) (B : Machine) (t : ℕ) :
    (run (constM a) B t).2 = (fun y => B.trans y a)^[t] B.init := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem payoff_one_state {G : Game} {A : Machine} (B : Machine) (h : A.size = 1) :
    payoff₁ G A B = payoff₁ G (constM (A.out A.init)) B := by
  have hsub : Subsingleton A.Q := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h)
  have hfst : ∀ t, (run A B t).1 = A.init := fun t => Subsingleton.elim _ _
  have hsnd : ∀ t, (run A B t).2 = (run (constM (A.out A.init)) B t).2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show B.trans (run A B t).2 (A.out (run A B t).1) =
        B.trans (run (constM (A.out A.init)) B t).2 (A.out A.init)
      rw [ih, hfst]
  apply payoff₁_congr 0
  intro t _
  show G.u (A.out (run A B t).1) (B.out (run A B t).2) =
    G.u (A.out A.init) (B.out (run (constM (A.out A.init)) B t).2)
  rw [hfst, hsnd]

theorem payoff_one_one {G : Game} {A B : Machine} (hA : A.size = 1) (hB : B.size = 1) :
    payoff₁ G A B = G.u (A.out A.init) (B.out B.init) := by
  have : Subsingleton A.Q := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hA)
  have : Subsingleton B.Q := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hB)
  have hs : ∀ t, stream₁ G A B t = G.u (A.out A.init) (B.out B.init) := by
    intro t
    show G.u (A.out (run A B t).1) (B.out (run A B t).2) = _
    rw [Subsingleton.elim (run A B t).1 A.init, Subsingleton.elim (run A B t).2 B.init]
  exact le_antisymm (payoff₁_le (fun t => (hs t).le)) (le_payoff₁ (fun t => (hs t).ge))

end PDStateCost
