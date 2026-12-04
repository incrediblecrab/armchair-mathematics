import PDStateCost.Main

/-! # A potential bound, and the explicit equilibria of Propositions 4 and 7 -/

open Finset

namespace PDStateCost

/-- A potential bound: if every edge `(q, a)` allowed by `ok` satisfies
`u(a, σ(q)) + φ(μ(q, a)) − φ(q) ≤ v`, and the run eventually uses only allowed edges, then the
responder's payoff is at most `v`. -/
theorem potential_bound (G : Game) (A B : Machine) (φ : B.Q → ℝ) (v : ℝ)
    (ok : B.Q → Act → Prop)
    (hφ : ∀ q a, ok q a → G.u a (B.out q) + φ (B.trans q a) - φ q ≤ v)
    (hok : ∃ m, ∀ t, m ≤ t → ok (run A B t).2 (A.out (run A B t).1)) :
    payoff₁ G A B ≤ v := by
  obtain ⟨m₀, hm₀⟩ := hok
  obtain ⟨m, p, hp, hper⟩ := exists_run_period A B
  let M := max m m₀
  have hmM : m ≤ M := le_max_left _ _
  have hm₀M : m₀ ≤ M := le_max_right _ _
  have hS : SPer (stream₁ G A B) M p := by
    refine ⟨hp, ?_⟩
    intro t ht
    unfold stream₁
    rw [hper t (hmM.trans ht)]
  let F : ℕ → ℝ := fun t => φ (run A B t).2
  have hstep (t : ℕ) (ht : M ≤ t) :
      stream₁ G A B t + F (t + 1) - F t ≤ v :=
    hφ _ _ (hm₀ t (hm₀M.trans ht))
  have hsum (n : ℕ) :
      (∑ j ∈ range n, stream₁ G A B (M + j)) + F (M + n) - F M ≤ (n : ℝ) * v := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : stream₁ G A B (M + n) + F (M + n.succ) - F (M + n) ≤ v :=
        hstep (M + n) (by omega)
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, hs]
  have hret : F (M + p) = F M :=
    congrArg (fun z : A.Q × B.Q => φ z.2) (hper M hmM)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [payoff₁_eq hS, winAvg, div_le_iff₀ hpR, mul_comm v (p : ℝ)]
  simpa [hret] using hsum p

/-- The two-state alternator `M^a` (page 6): `σ(c) = C`, `σ(d) = D`, `μ(c, ·) = d`, `μ(d, C) = c`,
`μ(d, D) = d`. Each state is named by its output, so `altM .C` is `M^a(c)` and `altM .D` is
`M^a(d)`. -/
def altM (s : Act) : Machine where
  Q := Act
  init := s
  out q := q
  trans q b := match q, b with
    | .C, _ => .D
    | .D, .C => .C
    | .D, .D => .D

theorem payoff_pairG1 (G : Game) (A B : Machine) (h : run A B 3 = run A B 1) :
    payoff₁ G A B = (stream₁ G A B 1 + stream₁ G A B 2) / 2 := by
  have hp : SPer (stream₁ G A B) 1 2 := by
    refine ⟨by decide, ?_⟩
    intro t ht
    unfold stream₁
    rw [run_periodic (m := 1) (p := 2) h t ht]
  simpa [winAvg, Finset.sum_range_succ] using payoff₁_eq hp

theorem alt_boundG1 {G : Game} (hG : G.Regular) (A : Machine) (s : Act) :
    payoff₁ G A (altM s) ≤ (G.T + G.S) / 2 := by
  let φ : Act → ℝ := fun q => if q = .C then (G.T - G.S) / 2 else 0
  refine potential_bound G A (altM s) φ _ (fun _ _ => True) ?_ ⟨0, fun _ _ => True.intro⟩
  intro q a _
  change Act at q
  cases q <;> cases a <;> simp [φ, altM, Game.u] <;>
    linarith only [hG.1, hG.2.2.2.2]

theorem alt_const_leG1 {G : Game} (hG : G.Regular) (a s : Act) :
    payoff₁ G (constM a) (altM s) ≤ (G.R + G.S) / 2 := by
  have h : run (constM a) (altM s) 3 = run (constM a) (altM s) 1 := by
    cases a <;> cases s <;> rfl
  rw [payoff_pairG1 G _ _ h]
  cases a <;> cases s <;> simp [stream₁, run, constM, altM, Game.u] <;>
    linarith only [hG.2.2.2.2]

theorem alt_bestG1 {G : Game} (hG : G.Regular) (a b : Act)
    (hpay : payoff₁ G (altM a) (altM b) = (G.T + G.S) / 2) :
    BR G (lamAlt G) (altM a) (altM b) := by
  have hsz : (altM a).size = 2 := by
    change Fintype.card Act = 2
    decide
  have hlam : lamAlt G = (G.T - G.R) / 2 := by
    unfold lamAlt
    exact min_eq_left (by linarith only [hG.2.2.2.2])
  have hc : 0 ≤ (G.T - G.R) / 2 := by linarith only [hG.1]
  intro A
  simp only [hpay, hsz, hlam, Nat.cast_ofNat]
  by_cases h₁ : A.size = 1
  · rw [payoff_one_state (altM b) h₁, h₁]
    simp only [Nat.cast_one, mul_one]
    linarith only [alt_const_leG1 hG (A.out A.init) b]
  · have hpos : 0 < A.size := by
      change 0 < Fintype.card A.Q
      exact Fintype.card_pos_iff.mpr ⟨A.init⟩
    have hn : 2 ≤ A.size := by omega
    have hR : (2 : ℝ) ≤ (A.size : ℝ) := by exact_mod_cast hn
    exact sub_le_sub (alt_boundG1 hG A b) (mul_le_mul_of_nonneg_left hR hc)

/-- Proposition 7 at `λ = λ_alt` in the regular regime. -/
theorem alt_NE {G : Game} (hG : G.Regular) :
    IsNE G (lamAlt G) (altM .C) (altM .D) ∧
    profile G (altM .C) (altM .D) = ((G.T + G.S) / 2, (G.T + G.S) / 2) := by
  have hCD : payoff₁ G (altM .C) (altM .D) = (G.T + G.S) / 2 :=
    payoff_pairG1 G (altM .C) (altM .D) rfl
  have hDC : payoff₁ G (altM .D) (altM .C) = (G.T + G.S) / 2 := by
    calc
      payoff₁ G (altM .D) (altM .C) = (G.S + G.T) / 2 :=
        payoff_pairG1 G (altM .D) (altM .C) rfl
      _ = _ := by rw [add_comm G.S G.T]
  refine ⟨isNE_iff.mpr ⟨alt_bestG1 hG .C .D hCD, alt_bestG1 hG .D .C hDC⟩, ?_⟩
  unfold profile
  rw [hCD, ← payoff₁_swap G (altM .C) (altM .D), hDC]

/-- The password machine of Proposition 4 (page 4): states `q₁, …, q_N, q_C` (here `0, …, N − 1`
and `N`), start `q₁`, output `D` in `q₁, …, q_N` and `C` in `q_C`; `μ(q_k, D) = q_{k+1}` for
`k < N`, `μ(q_N, D) = q_C`, `μ(q_C, C) = q_C`, and every other transition returns to `q₁`. -/
def pwM (N : ℕ) : Machine where
  Q := Fin (N + 1)
  init := 0
  out q := if (q : ℕ) = N then .C else .D
  trans q b :=
    if h : (q : ℕ) < N ∧ b = .D then ⟨(q : ℕ) + 1, Nat.succ_lt_succ h.1⟩
    else if (q : ℕ) = N ∧ b = .C then q else 0

theorem pw_out_G2 (N : ℕ) (q : Fin (N + 1)) :
    (pwM N).out q = (if q.val = N then Act.C else Act.D) := rfl

theorem pw_step_G2 (N : ℕ) (q : Fin (N + 1)) (a : Act) :
    Fin.val ((pwM N).trans q a) =
      (if q.val < N ∧ a = .D then q.val + 1
       else if q.val = N ∧ a = .C then q.val else 0) := by
  by_cases h : q.val < N ∧ a = .D <;>
    by_cases h' : q.val = N ∧ a = .C <;> simp [pwM, h, h']

theorem pw_payoff_G2 (G : Game) (N : ℕ) :
    payoff₁ G (pwM N) (pwM N) = G.R := by
  have same (t : ℕ) :
      (run (pwM N) (pwM N) t).1 = (run (pwM N) (pwM N) t).2 :=
    congrArg Prod.fst (run_swap (pwM N) (pwM N) t)
  have posn (t : ℕ) : Fin.val (run (pwM N) (pwM N) t).2 = min t N := by
    induction t with
    | zero => simp [run, pwM]
    | succ t ih =>
      change Fin.val ((pwM N).trans (run (pwM N) (pwM N) t).2
        ((pwM N).out (run (pwM N) (pwM N) t).1)) = min (t + 1) N
      rw [same t, pw_step_G2 N (run (pwM N) (pwM N) t).2 ((pwM N).out (run (pwM N) (pwM N) t).2),
        pw_out_G2 N (run (pwM N) (pwM N) t).2, ih]
      by_cases ht : t < N
      · have ht' : t + 1 ≤ N := by omega
        simp [min_eq_left ht.le, min_eq_left ht', ht, ne_of_lt ht]
      · have hn : N ≤ t := by omega
        have hn' : N ≤ t + 1 := by omega
        simp [min_eq_right hn, min_eq_right hn']
  have tailR (t : ℕ) (ht : N ≤ t) :
      stream₁ G (pwM N) (pwM N) t = G.R := by
    have ho : (pwM N).out (run (pwM N) (pwM N) t).2 = .C := by
      rw [pw_out_G2 N (run (pwM N) (pwM N) t).2, if_pos ((posn t).trans (min_eq_right ht))]
    unfold stream₁
    rw [same t, ho]
    rfl
  have hp : SPer (stream₁ G (pwM N) (pwM N)) N 1 :=
    ⟨by decide, fun t ht => (tailR (t + 1) (by omega)).trans (tailR t ht).symm⟩
  rw [payoff₁_eq hp]
  simpa [winAvg, Finset.sum_range_succ] using tailR N (le_refl N)

theorem pw_iter_G2 (A : Machine) (N : ℕ) (hs : A.size ≤ N)
    (f : A.Q → A.Q) (z : A.Q)
    (hd : ∀ i < N, A.out ((f^[i]) z) = .D) :
    A.out ((f^[N]) z) ≠ .C := by
  classical
  intro hc
  have hcard : Fintype.card A.Q < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le hs
  obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => (f^[k.val]) z) hcard
  have clash (i j : ℕ) (hij : i < j) (hj : j ≤ N)
      (he : (f^[i]) z = (f^[j]) z) : False := by
    have ee : (f^[N - j + i]) z = (f^[N - j + j]) z := by
      simpa only [Function.iterate_add_apply] using congrArg (f^[N - j]) he
    rw [Nat.sub_add_cancel hj] at ee
    have bad := hd (N - j + i) (by omega)
    rw [ee, hc] at bad
    cases bad
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hij | hji
  · exact clash i.val j.val hij (by omega) e
  · exact clash j.val i.val hji (by omega) e.symm

theorem pw_small_G2 (A : Machine) (N : ℕ) (hs : A.size ≤ N) :
    ∀ t, ¬ (Fin.val (run A (pwM N) t).2 = N ∧ A.out (run A (pwM N) t).1 = .C) := by
  let f : A.Q → A.Q := fun q => A.trans q .D
  let x (t : ℕ) : A.Q := (run A (pwM N) t).1
  let y (t : ℕ) : Fin (N + 1) := (run A (pwM N) t).2
  have hx (t : ℕ) : x (t + 1) = A.trans (x t) ((pwM N).out (y t)) := rfl
  have hy (t : ℕ) : y (t + 1) = (pwM N).trans (y t) (A.out (x t)) := rfl
  let Inv (t : ℕ) : Prop := ∃ z : A.Q, (f^[(y t).val]) z = x t ∧
    ∀ i < (y t).val, A.out ((f^[i]) z) = .D
  have reset (t : ℕ) (hk : (y t).val = 0) : Inv t := by
    refine ⟨x t, ?_, ?_⟩
    · rw [hk]; rfl
    · intro i hi
      rw [hk] at hi
      omega
  have blocked (t : ℕ) (ht : Inv t) :
      ¬ ((y t).val = N ∧ A.out (x t) = .C) := by
    obtain ⟨z, hz, hd⟩ := ht
    rintro ⟨hk, hc⟩
    rw [hk] at hz hd
    exact pw_iter_G2 A N hs f z hd (by simpa only [hz] using hc)
  have inv (t : ℕ) : Inv t := by
    induction t with
    | zero => exact reset 0 (by simp [y, run, pwM])
    | succ t ih =>
      by_cases h : (y t).val < N ∧ A.out (x t) = .D
      · obtain ⟨z, hz, hd⟩ := ih
        have hk : (y (t + 1)).val = (y t).val + 1 := by
          rw [hy t, pw_step_G2, if_pos h]
        have ho : (pwM N).out (y t) = .D := by
          rw [pw_out_G2, if_neg (ne_of_lt h.1)]
        refine ⟨z, ?_, ?_⟩
        · rw [hk, Function.iterate_succ_apply', hz, hx t, ho]
        · intro i hi
          rw [hk] at hi
          by_cases hlt : i < (y t).val
          · exact hd i hlt
          · have he : i = (y t).val := by omega
            simpa only [he, hz] using h.2
      · apply reset (t + 1)
        rw [hy t, pw_step_G2, if_neg h, if_neg (blocked t ih)]
  exact fun t => blocked t (inv t)

theorem pw_bound_G2 (G : Game) (N : ℕ) (A : Machine) (v : ℝ)
    (hP : G.P ≤ v) (hS : G.S ≤ v) (hT : G.T - (N : ℝ) * (v - G.P) ≤ v)
    (hC : ∀ t, Fin.val (run A (pwM N) t).2 = N →
      A.out (run A (pwM N) t).1 = .C → G.R ≤ v) :
    payoff₁ G A (pwM N) ≤ v := by
  apply potential_bound G A (pwM N)
    (fun q : Fin (N + 1) => (q.val : ℝ) * (v - G.P)) v
    (fun (q : Fin (N + 1)) (a : Act) => q.val = N → a = .C → G.R ≤ v)
  · intro q a ha
    change G.u a ((pwM N).out q) + (Fin.val ((pwM N).trans q a) : ℝ) * (v - G.P) -
      (Fin.val q : ℝ) * (v - G.P) ≤ v
    rw [pw_out_G2 N q, pw_step_G2 N q a]
    by_cases h : Fin.val q = N
    · cases a with
      | C => simpa [h, Game.u] using ha h rfl
      | D => simpa [h, Game.u] using hT
    · have hlt : Fin.val q < N := by
        have hq := (q : Fin (N + 1)).isLt
        omega
      have hphi : 0 ≤ (Fin.val q : ℝ) * (v - G.P) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hP)
      cases a with
      | C => simp [h, hlt, Game.u] <;> linarith only [hS, hphi]
      | D => simp [h, hlt, Game.u, Nat.cast_add] <;> nlinarith only
  · exact ⟨0, fun t _ => hC t⟩

/-- Proposition 4, sufficiency: two password machines form an NE yielding `(R, R)` at `λ = g(N)`
whenever `g(N) ≥ 0`. -/
theorem pw_NE {G : Game} (hG : G.Regular) (N : ℕ) (hN : 1 ≤ N) (hgN : 0 ≤ g G N) :
    IsNE G (g G N) (pwM N) (pwM N) ∧ profile G (pwM N) (pwM N) = (G.R, G.R) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 0 < (N : ℝ) + 1 := by linarith
  have hTR : G.T - (N : ℝ) * (G.R - G.P) ≤ G.R := by
    have hh := hgN
    unfold g at hh
    have hh' := (le_div_iff₀ (mul_pos hn hn1)).mp hh
    linarith only [hh']
  let b : ℝ := ((N : ℝ) * G.P + G.T) / ((N : ℝ) + 1)
  have hb : b * ((N : ℝ) + 1) = (N : ℝ) * G.P + G.T :=
    div_mul_cancel₀ _ (ne_of_gt hn1)
  have hPb : G.P ≤ b := by
    apply (le_div_iff₀ hn1).2
    nlinarith only [hG.1, hG.2.1]
  have hcost : g G N * (N : ℝ) = G.R - b := by
    dsimp [g, b]
    field_simp [ne_of_gt hn, ne_of_gt hn1] <;> ring
  have hself := pw_payoff_G2 G N
  have hsize : (pwM N).size = N + 1 := by
    change Fintype.card (Fin (N + 1)) = N + 1
    exact Fintype.card_fin _
  have hbr : BR G (g G N) (pwM N) (pwM N) := by
    intro A
    simp only [hself, hsize, Nat.cast_add, Nat.cast_one]
    by_cases h : N + 1 ≤ A.size
    · have hp := pw_bound_G2 G N A G.R hG.2.1.le (lt_trans hG.2.2.1 hG.2.1).le
        hTR (fun _ _ _ => le_rfl)
      have hsR : (N : ℝ) + 1 ≤ (A.size : ℝ) := by exact_mod_cast h
      exact sub_le_sub hp (mul_le_mul_of_nonneg_left hsR hgN)
    · have hs : A.size ≤ N := by omega
      have hp := pw_bound_G2 G N A b hPb (le_trans hG.2.2.1.le hPb)
        (by nlinarith only [hb])
        (fun t hy ha => False.elim (pw_small_G2 A N hs t ⟨hy, ha⟩))
      have hone : 1 ≤ A.size := by
        letI : Nonempty A.Q := ⟨A.init⟩
        change 0 < Fintype.card A.Q
        exact Fintype.card_pos
      have honeR : (1 : ℝ) ≤ (A.size : ℝ) := by exact_mod_cast hone
      calc
        payoff₁ G A (pwM N) - g G N * (A.size : ℝ) ≤ b - g G N * 1 :=
          sub_le_sub hp (mul_le_mul_of_nonneg_left honeR hgN)
        _ = G.R - g G N * ((N : ℝ) + 1) := by
          rw [mul_add (g G N) (N : ℝ) 1, hcost] <;> ring
  refine ⟨isNE_iff.mpr ⟨hbr, hbr⟩, ?_⟩
  rw [profile, ← payoff₁_swap G (pwM N) (pwM N), hself]

end PDStateCost
