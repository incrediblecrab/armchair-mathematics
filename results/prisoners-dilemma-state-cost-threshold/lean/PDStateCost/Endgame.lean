import PDStateCost.Equilibrium

/-! # Alternation and the endgame -/

open Finset

namespace PDStateCost


theorem alternation {G : Game} {c : ℝ} {A B : Machine} (hG : G.Regular) (hc : 0 < c)
    (hc1 : (G.T - G.R) / 2 < c) (hg : ∀ N : ℕ, 1 ≤ N → g G N < c)
    (hBR : BR G c A B) (hsz : A.size = B.size) (hk : 2 ≤ B.size)
    (hfl2 : G.P + ((B.size : ℝ) - 1) * c ≤ payoff₁ G B A)
    (hcomp : ∃ m, ∀ t, m ≤ t → A.out (run A B t).1 ≠ B.out (run A B t).2) :
    ∃ yC yD : B.Q, B.out yC = .C ∧ B.out yD = .D ∧ B.trans yC .D = yD ∧ B.trans yD .C = yC ∧
      B.size ≤ 3 ∧ payoff₁ G A B = (G.T + G.S) / 2 := by
  classical
  obtain ⟨m, hm⟩ := hcomp
  obtain ⟨hRT, hPR, hSP, hTS, hreg⟩ := hG
  have hPT : G.P ≤ G.T := by linarith
  have hfl1 := BR.floor hBR hPT
  rw [hsz] at hfl1
  have hAct : ∀ x : Act, x ≠ .C → x = .D := by
    intro x hx; cases x
    · exact absurd rfl hx
    · rfl
  -- player 1 complements the opponent from time m on
  have hA : ∀ t, m ≤ t →
      A.out (run A B t).1 = (if B.out (run A B t).2 = .C then .D else .C) := by
    intro t ht
    have h := hm t ht
    generalize A.out (run A B t).1 = x at h ⊢
    generalize B.out (run A B t).2 = y at h ⊢
    cases x <;> cases y <;> simp_all
  have hstep : ∀ t, m ≤ t → (run A B (t + 1)).2 =
      B.trans (run A B t).2 (if B.out (run A B t).2 = .C then .D else .C) := by
    intro t ht
    show B.trans (run A B t).2 (A.out (run A B t).1) = _
    rw [hA t ht]
  have hs1 : ∀ t, m ≤ t →
      stream₁ G A B t = if B.out (run A B t).2 = .C then G.T else G.S := by
    intro t ht
    unfold stream₁
    rw [hA t ht]
    generalize B.out (run A B t).2 = y
    cases y <;> simp [Game.u]
  have hs2 : ∀ t, m ≤ t →
      stream₂ G A B t = if B.out (run A B t).2 = .C then G.S else G.T := by
    intro t ht
    unfold stream₂
    rw [hA t ht]
    generalize B.out (run A B t).2 = y
    cases y <;> simp [Game.u]
  -- pigeonhole on the opponent's states m, m+1, ..., m+|B|
  have hcard : Fintype.card B.Q < Fintype.card (Fin (B.size + 1)) := by
    rw [Fintype.card_fin]; unfold Machine.size; omega
  obtain ⟨i, j, hij, hy⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (B.size + 1) => (run A B (m + n)).2) hcard
  have key : ∃ a b : ℕ, a < b ∧ b ≤ B.size ∧ (run A B (m + a)).2 = (run A B (m + b)).2 := by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact ⟨i, j, h, Nat.lt_succ_iff.mp j.isLt, hy⟩
    · exact ⟨j, i, h, Nat.lt_succ_iff.mp i.isLt, hy.symm⟩
  obtain ⟨a, b, hab, hbk, hyab⟩ := key
  have hper : ∀ n, (run A B (m + a + n)).2 = (run A B (m + b + n)).2 := by
    intro n
    induction n with
    | zero => simpa using hyab
    | succ n ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, hstep (m + a + n) (by omega),
        hstep (m + b + n) (by omega), ih]
  have hyper : ∀ t, m + a ≤ t → (run A B (t + (b - a))).2 = (run A B t).2 := by
    intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    have e : m + a + n + (b - a) = m + b + n := by omega
    rw [e, hper n]
  have hd : 0 < b - a := by omega
  have hS1 : SPer (stream₁ G A B) (m + a) (b - a) := ⟨hd, fun t ht => by
    rw [hs1 (t + (b - a)) (by omega), hs1 t (by omega), hyper t ht]⟩
  have hS2 : SPer (stream₂ G A B) (m + a) (b - a) := ⟨hd, fun t ht => by
    rw [hs2 (t + (b - a)) (by omega), hs2 t (by omega), hyper t ht]⟩
  have hv1 := payoff₁_eq hS1
  have hv2 : payoff₁ G B A = winAvg (stream₂ G A B) (m + a) (b - a) := by
    rw [payoff₁_swap]; exact payoff₂_eq hS2
  -- the two payoffs sum to T + S
  have hsum : winAvg (stream₁ G A B) (m + a) (b - a) + winAvg (stream₂ G A B) (m + a) (b - a)
      = G.T + G.S := by
    unfold winAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ range (b - a),
        stream₁ G A B (m + a + j) + stream₂ G A B (m + a + j) = G.T + G.S := by
      intro j _
      rw [hs1 _ (by omega), hs2 _ (by omega)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hne : ((b - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  have hg1 : g G 1 = ((G.R - G.P) - (G.T - G.R)) / 2 := by
    unfold g; push_cast; ring
  have h6 : G.T - G.P < 6 * c := by
    have := hg 1 le_rfl
    rw [hg1] at this
    linarith
  have hk3 : B.size ≤ 3 := by
    by_contra hcon
    have h4 : (4 : ℝ) ≤ (B.size : ℝ) := by exact_mod_cast (show 4 ≤ B.size by omega)
    have h3c : 3 * c ≤ ((B.size : ℝ) - 1) * c := by nlinarith
    linarith [hsum, hv1, hv2]
  have hk2 : (2 : ℝ) ≤ (B.size : ℝ) := by exact_mod_cast hk
  have hkc : c ≤ ((B.size : ℝ) - 1) * c := by nlinarith
  have hs1' : ∀ j, stream₁ G A B (m + a + j) =
      if B.out (run A B (m + a + j)).2 = .C then G.T else G.S := fun j => hs1 _ (by omega)
  have hs2' : ∀ j, stream₂ G A B (m + a + j) =
      if B.out (run A B (m + a + j)).2 = .C then G.S else G.T := fun j => hs2 _ (by omega)
  rcases (show b - a = 1 ∨ b - a = 2 ∨ b - a = 3 by omega) with hd' | hd' | hd'
  · -- period one: someone gets S every period
    rw [hd'] at hv1 hv2
    simp only [winAvg, Finset.sum_range_succ, Finset.sum_range_zero, hs1', hs2', Nat.cast_one,
      zero_add, div_one] at hv1 hv2
    split_ifs at hv1 hv2 <;> linarith
  · -- period two: strict alternation
    rw [hd'] at hv1 hv2
    have hy2 := hyper (m + a) le_rfl
    rw [hd'] at hy2
    have st0 := hstep (m + a + 0) (by omega)
    have st1 := hstep (m + a + 1) (by omega)
    simp only [winAvg, Finset.sum_range_succ, Finset.sum_range_zero, hs1', hs2', Nat.cast_ofNat,
      zero_add] at hv1 hv2
    by_cases h0 : B.out (run A B (m + a + 0)).2 = .C <;>
      by_cases h1 : B.out (run A B (m + a + 1)).2 = .C
    · rw [if_pos h0, if_pos h1] at hv2; linarith
    · rw [if_pos h0, if_neg h1] at hv1
      rw [if_pos h0] at st0
      rw [if_neg h1] at st1
      refine ⟨(run A B (m + a + 0)).2, (run A B (m + a + 1)).2, h0, hAct _ h1, st0.symm, ?_,
        hk3, by linarith⟩
      rw [← st1]
      exact hy2
    · rw [if_neg h0, if_pos h1] at hv1
      rw [if_neg h0] at st0
      rw [if_pos h1] at st1
      refine ⟨(run A B (m + a + 1)).2, (run A B (m + a + 0)).2, h1, hAct _ h0, ?_, st0.symm,
        hk3, by linarith⟩
      rw [← st1]
      exact hy2
    · rw [if_neg h0, if_neg h1] at hv1; linarith
  · -- period three: the poorer player cannot meet the all-D floor
    have hk3' : (3 : ℝ) ≤ (B.size : ℝ) := by exact_mod_cast (show 3 ≤ B.size by omega)
    have h2c : 2 * c ≤ ((B.size : ℝ) - 1) * c := by nlinarith
    rw [hd'] at hv1 hv2
    simp only [winAvg, Finset.sum_range_succ, Finset.sum_range_zero, hs1', hs2', Nat.cast_ofNat,
      zero_add] at hv1 hv2
    split_ifs at hv1 hv2 <;> linarith

/-- The two-state response that plays `D` first and then alternates; its `D` state, on input `D`,
moves to `a`. -/
def entryM (a : Act) : Machine where
  Q := Act
  init := .D
  out s := s
  trans s b := match s, b with
    | .C, _ => .D
    | .D, .C => .C
    | .D, .D => a

theorem stream₁_SPer_of_run {G : Game} {A B : Machine} {m p : ℕ} (hp : 0 < p)
    (h : ∀ t, m ≤ t → run A B (t + p) = run A B t) : SPer (stream₁ G A B) m p :=
  ⟨hp, fun t ht => by unfold stream₁; rw [h t ht]⟩

theorem allC_bound {G : Game} (hG : G.Regular) (B : Machine)
    (hB : ∀ y, B.out y = .D → B.out (B.trans y .C) = .C) :
    (G.R + G.S) / 2 ≤ payoff₁ G (constM .C) B := by
  obtain ⟨hTR, hRP, hSP, -, -⟩ := hG
  obtain ⟨m, p, hp, hper⟩ := exists_run_period (constM .C) B
  have hS : SPer (stream₁ G (constM .C) B) m p := stream₁_SPer_of_run hp hper
  have hstep : ∀ t, (run (constM .C) B (t + 1)).2 = B.trans (run (constM .C) B t).2 .C :=
    fun t => rfl
  have hwt : ∀ t, stream₁ G (constM .C) B t = G.u .C (B.out (run (constM .C) B t).2) :=
    fun t => rfl
  have hpair : ∀ t, G.R + G.S ≤
      stream₁ G (constM .C) B t + stream₁ G (constM .C) B (t + 1) := by
    intro t
    rw [hwt, hwt, hstep]
    cases h : B.out (run (constM .C) B t).2 with
    | C =>
      cases h' : B.out (B.trans (run (constM .C) B t).2 .C) with
      | C => simp only [Game.u]; linarith
      | D => simp only [Game.u]; linarith
    | D =>
      rw [hB _ h]; simp only [Game.u]; linarith
  have hS'' : SPer (fun t => stream₁ G (constM .C) B t + stream₁ G (constM .C) B (t + 1)) m p :=
    ⟨hp, fun t ht => by
      show stream₁ G (constM .C) B (t + p) + stream₁ G (constM .C) B (t + p + 1) =
        stream₁ G (constM .C) B t + stream₁ G (constM .C) B (t + 1)
      rw [hS.2 t ht, show t + p + 1 = (t + 1) + p by omega, hS.2 (t + 1) (by omega)]⟩
  have h1 := le_winAvg hS'' (fun t _ => hpair t)
  have hS1 : SPer (stream₁ G (constM .C) B) (m + 1) p := ⟨hp, fun t ht => hS.2 t (by omega)⟩
  have hsplit : winAvg (fun t => stream₁ G (constM .C) B t + stream₁ G (constM .C) B (t + 1)) m p
      = winAvg (stream₁ G (constM .C) B) m p + winAvg (stream₁ G (constM .C) B) (m + 1) p := by
    unfold winAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show m + 1 + j = m + j + 1 by omega]
  rw [hsplit, winAvg_unique hS1 hS] at h1
  rw [payoff₁_eq hS]
  linarith

theorem entry_payoff_D {G : Game} {B : Machine} (yC yD : B.Q)
    (h1 : B.out yC = .C) (h2 : B.out yD = .D) (h3 : B.trans yC .D = yD)
    (h4 : B.trans yD .C = yC)
    (hz : B.out B.init = .D) (hzD : B.trans B.init .D = yC) :
    payoff₁ G (entryM .D) B = (G.T + G.S) / 2 := by
  have r1 : run (entryM .D) B 1 = (Act.D, yC) := by
    show ((entryM .D).trans .D (B.out B.init), B.trans B.init .D) = _
    rw [hz, hzD]; rfl
  have r2 : run (entryM .D) B 2 = (Act.C, yD) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, r1]
    show ((entryM .D).trans .D (B.out yC), B.trans yC .D) = _
    rw [h1, h3]; rfl
  have r3 : run (entryM .D) B (1 + 2) = run (entryM .D) B 1 := by
    rw [show 1 + 2 = 2 + 1 from rfl, run_succ, r2, r1]
    show ((entryM .D).trans .C (B.out yD), B.trans yD .C) = _
    rw [h2, h4]; rfl
  have hS : SPer (stream₁ G (entryM .D) B) 1 2 := ⟨by norm_num, fun t ht => by
    unfold stream₁; rw [run_periodic r3 t ht]⟩
  have s1 : stream₁ G (entryM .D) B 1 = G.T := by
    unfold stream₁; rw [r1]
    show G.u Act.D (B.out yC) = G.T
    rw [h1]; rfl
  have s2 : stream₁ G (entryM .D) B 2 = G.S := by
    unfold stream₁; rw [r2]
    show G.u Act.C (B.out yD) = G.S
    rw [h2]; rfl
  have hw : winAvg (stream₁ G (entryM .D) B) 1 2 =
      (stream₁ G (entryM .D) B 1 + stream₁ G (entryM .D) B 2) / 2 := by
    simp [winAvg, Finset.sum_range_succ]
  rw [payoff₁_eq hS, hw, s1, s2]

theorem entry_payoff_C {G : Game} {B : Machine} (yC yD : B.Q)
    (h1 : B.out yC = .C) (h2 : B.out yD = .D) (h3 : B.trans yC .D = yD)
    (h4 : B.trans yD .C = yC)
    (hz : B.out B.init = .D) (hzD : B.trans B.init .D = yD) :
    payoff₁ G (entryM .C) B = (G.T + G.S) / 2 := by
  have r1 : run (entryM .C) B 1 = (Act.C, yD) := by
    show ((entryM .C).trans .D (B.out B.init), B.trans B.init .D) = _
    rw [hz, hzD]; rfl
  have r2 : run (entryM .C) B 2 = (Act.D, yC) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, r1]
    show ((entryM .C).trans .C (B.out yD), B.trans yD .C) = _
    rw [h2, h4]; rfl
  have r3 : run (entryM .C) B (1 + 2) = run (entryM .C) B 1 := by
    rw [show 1 + 2 = 2 + 1 from rfl, run_succ, r2, r1]
    show ((entryM .C).trans .D (B.out yC), B.trans yC .D) = _
    rw [h1, h3]; rfl
  have hS : SPer (stream₁ G (entryM .C) B) 1 2 := ⟨by norm_num, fun t ht => by
    unfold stream₁; rw [run_periodic r3 t ht]⟩
  have s1 : stream₁ G (entryM .C) B 1 = G.S := by
    unfold stream₁; rw [r1]
    show G.u Act.C (B.out yD) = G.S
    rw [h2]; rfl
  have s2 : stream₁ G (entryM .C) B 2 = G.T := by
    unfold stream₁; rw [r2]
    show G.u Act.D (B.out yC) = G.T
    rw [h1]; rfl
  have hw : winAvg (stream₁ G (entryM .C) B) 1 2 =
      (stream₁ G (entryM .C) B 1 + stream₁ G (entryM .C) B 2) / 2 := by
    simp [winAvg, Finset.sum_range_succ]
  rw [payoff₁_eq hS, hw, s1, s2, add_comm G.S G.T]

theorem entryM_size (a : Act) : (entryM a).size = 2 := by
  show Fintype.card Act = 2
  decide

theorem endgame {G : Game} {c : ℝ} {A B : Machine} (hG : G.Regular) (hc : 0 < c)
    (hc1 : (G.T - G.R) / 2 < c) (hBR : BR G c A B) (hsz : A.size = B.size) (hk : 2 ≤ B.size)
    (hk3 : B.size ≤ 3) (hv : payoff₁ G A B = (G.T + G.S) / 2) (yC yD : B.Q)
    (h1 : B.out yC = .C) (h2 : B.out yD = .D) (h3 : B.trans yC .D = yD) (h4 : B.trans yD .C = yC) :
    B.out B.init = .D ∧ B.trans B.init .D = B.init := by
  classical
  have hreg := hG
  obtain ⟨hTR, hRP, hSP, hTS, hPRS⟩ := hG
  have hne : yC ≠ yD := by
    intro h; rw [h, h2] at h1; cases h1
  -- (a) the all-C deviation is profitable when no two D outputs can follow each other
  have hAC : (∀ y, B.out y = .D → B.out (B.trans y .C) = .C) → False := by
    intro hB
    have hA := allC_bound hreg B hB
    have hbr := hBR (constM .C)
    rw [constM_size, hv, hsz] at hbr
    push_cast at hbr
    have hk' : (2 : ℝ) ≤ (B.size : ℝ) := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hk' hc.le
    linarith
  -- (b) a response with fewer than three states cannot earn the equilibrium payoff
  have hTwo : B.size = 3 → ∀ A' : Machine, A'.size < 3 →
      payoff₁ G A' B = (G.T + G.S) / 2 → False := by
    intro h3' A' hs hp
    have := hBR.payoff_lt hc A' (by rw [hsz, h3']; exact hs)
    rw [hp, hv] at this
    exact lt_irrefl _ this
  rcases (show B.size = 2 ∨ B.size = 3 by omega) with h2' | h3'
  · exfalso
    have huniv : ({yC, yD} : Finset B.Q) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hne]; exact h2'.symm
    have hall : ∀ y, y = yC ∨ y = yD := by
      intro y
      have hy : y ∈ ({yC, yD} : Finset B.Q) := by rw [huniv]; exact Finset.mem_univ y
      simpa using hy
    apply hAC
    intro y hy
    rcases hall y with h | h
    · rw [h, h1] at hy; cases hy
    · rw [h, h4]; exact h1
  · have hthird : ∃ z, z ≠ yC ∧ z ≠ yD := by
      by_contra hcon
      push_neg at hcon
      have hsub : (Finset.univ : Finset B.Q) ⊆ {yC, yD} := by
        intro y _
        by_cases hy : y = yC
        · simp [hy]
        · simp [hcon y hy]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_pair hne] at hle
      have : B.size ≤ 2 := hle
      omega
    by_cases hi : B.init = yC ∨ B.init = yD
    · exfalso
      let pol : B.Q → Act := fun y => if y = yC then .D else .C
      have fC : fstep B pol yC = yD := by simp [fstep, pol, h3]
      have fD : fstep B pol yD = yC := by simp [fstep, pol, hne.symm, h4]
      have hmem : ∀ t, (fstep B pol)^[t] B.init = yC ∨ (fstep B pol)^[t] B.init = yD := by
        intro t
        induction t with
        | zero => simpa using hi
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h <;> rw [h] <;> simp [fC, fD]
      have hper2 : ∀ t, (fstep B pol)^[t + 2] B.init = (fstep B pol)^[t] B.init := by
        intro t
        rw [show t + 2 = (t + 1) + 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        rcases hmem t with h | h <;> rw [h] <;> simp [fC, fD]
      have hw : ∀ t, stream₁ G (posM B pol) B t + stream₁ G (posM B pol) B (t + 1) =
          G.T + G.S := by
        intro t
        rw [stream₁_posM, stream₁_posM, Function.iterate_succ_apply']
        rcases hmem t with h | h <;> rw [h] <;>
          simp [fC, fD, pol, hne.symm, h1, h2, Game.u] <;> ring
      have hS : SPer (stream₁ G (posM B pol) B) 0 2 := ⟨by norm_num, fun t _ => by
        rw [stream₁_posM, stream₁_posM, hper2]⟩
      have hwin : winAvg (stream₁ G (posM B pol) B) 0 2 =
          (stream₁ G (posM B pol) B 0 + stream₁ G (posM B pol) B 1) / 2 := by
        simp [winAvg, Finset.sum_range_succ]
      have h0 := hw 0
      norm_num at h0
      have hpay : payoff₁ G (posM B pol) B = (G.T + G.S) / 2 := by
        rw [payoff₁_eq hS, hwin]; linarith
      obtain ⟨z, hz1, hz2⟩ := hthird
      have hlt := posM_size_lt B pol z (by
        intro t ht
        rcases hmem t with h | h <;> rw [h] at ht
        · exact hz1 ht.symm
        · exact hz2 ht.symm)
      exact hTwo h3' (posM B pol) (by omega) hpay
    · push_neg at hi
      obtain ⟨hiC, hiD⟩ := hi
      have hcard3 : ({yC, yD, B.init} : Finset B.Q).card = 3 :=
        Finset.card_eq_three.mpr ⟨yC, yD, B.init, hne, hiC.symm, hiD.symm, rfl⟩
      have huniv : ({yC, yD, B.init} : Finset B.Q) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard3]; exact h3'.symm
      have hall : ∀ y, y = yC ∨ y = yD ∨ y = B.init := by
        intro y
        have hy : y ∈ ({yC, yD, B.init} : Finset B.Q) := by
          rw [huniv]; exact Finset.mem_univ y
        simpa using hy
      cases hoz : B.out B.init with
      | C =>
        exfalso
        apply hAC
        intro y hy
        rcases hall y with h | h | h
        · rw [h, h1] at hy; cases hy
        · rw [h, h4]; exact h1
        · rw [h, hoz] at hy; cases hy
      | D =>
        refine ⟨rfl, ?_⟩
        rcases hall (B.trans B.init .D) with h | h | h
        · exfalso
          exact hTwo h3' (entryM .D) (by rw [entryM_size]; norm_num)
            (entry_payoff_D yC yD h1 h2 h3 h4 hoz h)
        · exfalso
          exact hTwo h3' (entryM .C) (by rw [entryM_size]; norm_num)
            (entry_payoff_C yC yD h1 h2 h3 h4 hoz h)
        · exact h

end PDStateCost
