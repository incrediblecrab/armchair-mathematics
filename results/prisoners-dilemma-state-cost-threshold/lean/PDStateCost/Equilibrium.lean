import PDStateCost.Walks

/-! # Consequences of a best response: sizes, floors, the merge lemma, complementing play -/

open Finset

namespace PDStateCost


theorem BR.payoff_le {G : Game} {c : ℝ} {A B : Machine} (h : BR G c A B) (hc : 0 ≤ c)
    (A' : Machine) (hs : A'.size ≤ A.size) : payoff₁ G A' B ≤ payoff₁ G A B := by
  have h1 := h A'
  have hs' : (A'.size : ℝ) ≤ A.size := by exact_mod_cast hs
  have h2 : c * (A'.size : ℝ) ≤ c * A.size := mul_le_mul_of_nonneg_left hs' hc
  linarith

theorem BR.payoff_lt {G : Game} {c : ℝ} {A B : Machine} (h : BR G c A B) (hc : 0 < c)
    (A' : Machine) (hs : A'.size < A.size) : payoff₁ G A' B < payoff₁ G A B := by
  have h1 := h A'
  have hs' : (A'.size : ℝ) < A.size := by exact_mod_cast hs
  have h2 : c * (A'.size : ℝ) < c * A.size := mul_lt_mul_of_pos_left hs' hc
  linarith

theorem BR.size_le {G : Game} {c : ℝ} {A B : Machine} (h : BR G c A B) (hc : 0 < c) :
    A.size ≤ B.size := by
  by_contra hlt
  push Not at hlt
  obtain ⟨pol, hpol⟩ := lemma1 G A B
  have h1 := posM_size_le B pol
  have h2 := h.payoff_lt hc (posM B pol) (lt_of_le_of_lt h1 hlt)
  linarith

theorem payoff_constD_ge (G : Game) (hG : G.P ≤ G.T) (B : Machine) :
    G.P ≤ payoff₁ G (constM .D) B := by
  apply le_payoff₁
  intro t
  show G.P ≤ G.u Act.D (B.out (run (constM Act.D) B t).2)
  cases B.out (run (constM Act.D) B t).2 <;> simp [Game.u, hG]

theorem BR.floor {G : Game} {c : ℝ} {A B : Machine} (h : BR G c A B) (hG : G.P ≤ G.T) :
    G.P + ((A.size : ℝ) - 1) * c ≤ payoff₁ G A B := by
  have h1 := h (constM .D)
  rw [constM_size] at h1
  have h2 := payoff_constD_ge G hG B
  push_cast at h1
  nlinarith

/-! ## Helpers for Chunk D -/

/-- The opponent's states against the one-state all-`D` machine. -/
def zD (B : Machine) (t : ℕ) : B.Q := (fun y => B.trans y Act.D)^[t] B.init

theorem zD_succ (B : Machine) (t : ℕ) : zD B (t + 1) = B.trans (zD B t) .D :=
  Function.iterate_succ_apply' _ _ _

theorem run_constD_snd (B : Machine) (t : ℕ) : (run (constM .D) B t).2 = zD B t :=
  run_constM_snd .D B t

theorem block_sum_ge (w : ℕ → ℝ) (k n : ℕ) (P T : ℝ) (hP : ∀ i, P ≤ w i)
    (i0 : ℕ) (hi0 : i0 < k) (hT : w (n + i0) = T) :
    ((k : ℝ) - 1) * P + T ≤ ∑ i ∈ range k, w (n + i) := by
  have key : w (n + i0) + ∑ x ∈ (range k).erase i0, w (n + x) = ∑ x ∈ range k, w (n + x) :=
    Finset.add_sum_erase (range k) (fun i => w (n + i)) (mem_range.mpr hi0)
  have hcard : ((range k).erase i0).card = k - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hi0), card_range]
  have hle : ((range k).erase i0).card • P ≤ ∑ x ∈ (range k).erase i0, w (n + x) :=
    Finset.card_nsmul_le_sum _ _ _ (fun i _ => hP _)
  rw [hcard, nsmul_eq_mul] at hle
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hk1] at hle
  rw [← key, hT]
  linarith

theorem SPer.mul {w : ℕ → ℝ} {m p : ℕ} (h : SPer w m p) {k : ℕ} (hk : 0 < k) :
    SPer w m (p * k) := by
  refine ⟨Nat.mul_pos h.1 hk, fun t ht => ?_⟩
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h.2 _ (by omega), ih]

theorem sum_blocks_ge (w : ℕ → ℝ) (m k : ℕ) (B0 : ℝ)
    (hb : ∀ n, B0 ≤ ∑ i ∈ range k, w (n + i)) :
    ∀ p : ℕ, (p : ℝ) * B0 ≤ ∑ j ∈ range (p * k), w (m + j) := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have := hb (m + p * k)
    simp only [Nat.add_assoc] at this
    push_cast
    linarith

open Classical in
/-- Collapse the state `y'` onto `y`. -/
noncomputable def mergeMap {B : Machine} (y y' : B.Q) (hne : y ≠ y') (q : B.Q) :
    {q : B.Q // q ≠ y'} :=
  if h : q = y' then ⟨y, hne⟩ else ⟨q, h⟩

theorem mergeMap_self {B : Machine} (y y' : B.Q) (hne : y ≠ y') :
    (mergeMap y y' hne y').1 = y := by
  simp [mergeMap]

theorem mergeMap_of_ne {B : Machine} (y y' : B.Q) (hne : y ≠ y') {q : B.Q} (hq : q ≠ y') :
    (mergeMap y y' hne q).1 = q := by
  simp [mergeMap, hq]

open Classical in
/-- The positional response to `B` with policy `pol` on all of `B`'s states, with `y'` merged
into `y`: the merged state reads its input to tell which of the two it stands for. -/
noncomputable def mergeM (B : Machine) (pol : B.Q → Act) (y y' : B.Q) (hne : y ≠ y') :
    Machine where
  Q := {q : B.Q // q ≠ y'}
  init := mergeMap y y' hne B.init
  out z := pol z.1
  trans z b := if z.1 = y ∧ b = B.out y' then mergeMap y y' hne (fstep B pol y')
    else mergeMap y y' hne (fstep B pol z.1)

theorem run_mergeM {B : Machine} (pol : B.Q → Act) (y y' : B.Q) (hne : y ≠ y')
    (hp : pol y = pol y') (ho : B.out y ≠ B.out y') (t : ℕ) :
    run (mergeM B pol y y' hne) B t =
      (mergeMap y y' hne ((fstep B pol)^[t] B.init), (fstep B pol)^[t] B.init) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, Function.iterate_succ_apply']
    generalize (fstep B pol)^[t] B.init = Y
    have hpY : pol (mergeMap y y' hne Y).1 = pol Y := by
      by_cases hY : Y = y'
      · rw [hY, mergeMap_self, hp]
      · rw [mergeMap_of_ne y y' hne hY]
    dsimp only [mergeM]
    refine Prod.ext ?_ ?_
    · dsimp only
      by_cases hY : Y = y'
      · rw [hY, mergeMap_self, if_pos ⟨rfl, rfl⟩]
      · rw [mergeMap_of_ne y y' hne hY]
        by_cases hYy : Y = y
        · rw [if_neg (fun h => ho (by rw [← hYy]; exact h.2))]
        · rw [if_neg (fun h => hYy h.1)]
    · dsimp only
      rw [hpY]; rfl

theorem stream₁_mergeM {B : Machine} (G : Game) (pol : B.Q → Act) (y y' : B.Q) (hne : y ≠ y')
    (hp : pol y = pol y') (ho : B.out y ≠ B.out y') (t : ℕ) :
    stream₁ G (mergeM B pol y y' hne) B t = stream₁ G (posM B pol) B t := by
  rw [stream₁_posM]
  unfold stream₁
  rw [run_mergeM pol y y' hne hp ho t]
  dsimp only [mergeM]
  by_cases hY : (fstep B pol)^[t] B.init = y'
  · rw [hY, mergeMap_self, hp]
  · rw [mergeMap_of_ne y y' hne hY]

theorem mergeM_size_lt {B : Machine} (pol : B.Q → Act) (y y' : B.Q) (hne : y ≠ y') :
    (mergeM B pol y y' hne).size < B.size := by
  classical
  have h1 : Fintype.card {q : B.Q // q ≠ y'} < Fintype.card B.Q :=
    Fintype.card_subtype_lt (p := fun q : B.Q => q ≠ y') (x := y') (by simp)
  have h2 : (mergeM B pol y y' hne).size = Fintype.card {q : B.Q // q ≠ y'} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h2]
  exact h1

section Classify
variable {G : Game} {c : ℝ} {A B : Machine} (hG : G.Regular) (hc : 0 < c) (hBR : BR G c A B)
  (hsz : A.size = B.size) (hk : 2 ≤ B.size)
include hG hc hBR hsz hk

theorem orbit_full (pol : B.Q → Act) (hv : payoff₁ G (posM B pol) B = payoff₁ G A B) :
    ∀ y, ∃ t, (fstep B pol)^[t] B.init = y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := hcon
  have h1 := posM_size_lt B pol y hy
  have h2 := hBR.payoff_lt hc (posM B pol) (by omega)
  linarith

theorem no_merge (pol : B.Q → Act) (hv : payoff₁ G (posM B pol) B = payoff₁ G A B) :
    ∀ y y', pol y = pol y' → B.out y = B.out y' := by
  intro y y' hp
  by_contra ho
  have hne : y ≠ y' := fun h => ho (by rw [h])
  have h1 : payoff₁ G (mergeM B pol y y' hne) B = payoff₁ G (posM B pol) B :=
    payoff₁_congr 0 (fun t _ => stream₁_mergeM G pol y y' hne hp ho t)
  have h2 := mergeM_size_lt pol y y' hne
  have h3 := hBR.payoff_lt hc (mergeM B pol y y' hne) (by omega)
  linarith

theorem pol_nonconst (pol : B.Q → Act) (hv : payoff₁ G (posM B pol) B = payoff₁ G A B) :
    ∀ a, ∃ y, pol y ≠ a := by
  intro a
  by_contra hcon
  push Not at hcon
  have hf : (fun y => B.trans y a) = fstep B pol := by
    funext y; simp [fstep, hcon y]
  have h1 : payoff₁ G (constM a) B = payoff₁ G (posM B pol) B := by
    apply payoff₁_congr 0
    intro t _
    rw [stream₁_posM]
    show G.u a (B.out (run (constM a) B t).2) = _
    rw [run_constM_snd, hf, hcon]
  have h2 := hBR.payoff_lt hc (constM a) (by rw [constM_size]; omega)
  linarith

theorem out_nonconst : ∀ a, ∃ y, B.out y ≠ a := by
  obtain ⟨hRT, hPR, hSP, -, -⟩ := id hG
  intro a
  by_contra hcon
  push Not at hcon
  have h1 : payoff₁ G A B ≤ G.u .D a := by
    apply payoff₁_le
    intro t
    unfold stream₁
    rw [hcon]
    cases A.out (run A B t).1 <;> cases a <;> simp [Game.u] <;> linarith
  have h2 : G.u .D a ≤ payoff₁ G (constM .D) B := by
    apply le_payoff₁
    intro t
    show G.u .D a ≤ G.u .D (B.out (run (constM .D) B t).2)
    rw [hcon]
  have h3 := hBR.payoff_lt hc (constM .D) (by rw [constM_size]; omega)
  linarith

theorem match_or_comp (pol : B.Q → Act) (hv : payoff₁ G (posM B pol) B = payoff₁ G A B) :
    (∀ y, pol y = B.out y) ∨ (∀ y, pol y ≠ B.out y) := by
  obtain ⟨y1, hy1⟩ := pol_nonconst hG hc hBR hsz hk pol hv .D
  obtain ⟨y2, hy2⟩ := pol_nonconst hG hc hBR hsz hk pol hv .C
  have e1 : pol y1 = .C := by
    cases h : pol y1
    · rfl
    · exact absurd h hy1
  have e2 : pol y2 = .D := by
    cases h : pol y2
    · exact absurd h hy2
    · rfl
  have hC : ∀ y, pol y = .C → B.out y = B.out y1 :=
    fun y h => no_merge hG hc hBR hsz hk pol hv y y1 (h.trans e1.symm)
  have hD : ∀ y, pol y = .D → B.out y = B.out y2 :=
    fun y h => no_merge hG hc hBR hsz hk pol hv y y2 (h.trans e2.symm)
  have hall : ∀ y, B.out y = B.out y1 ∨ B.out y = B.out y2 := by
    intro y
    cases h : pol y
    · exact Or.inl (hC y h)
    · exact Or.inr (hD y h)
  cases o1 : B.out y1 <;> cases o2 : B.out y2
  · exfalso
    obtain ⟨y, hy⟩ := out_nonconst hG hc hBR hsz hk .C
    rcases hall y with h | h
    · exact hy (h.trans o1)
    · exact hy (h.trans o2)
  · left
    intro y
    cases h : pol y
    · rw [hC y h, o1]
    · rw [hD y h, o2]
  · right
    intro y
    cases h : pol y
    · rw [hC y h, o1]; decide
    · rw [hD y h, o2]; decide
  · exfalso
    obtain ⟨y, hy⟩ := out_nonconst hG hc hBR hsz hk .D
    rcases hall y with h | h
    · exact hy (h.trans o1)
    · exact hy (h.trans o2)

theorem matching_bound (pol : B.Q → Act) (hv : payoff₁ G (posM B pol) B = payoff₁ G A B)
    (hm : ∀ y, pol y = B.out y) : c ≤ g G (B.size - 1) := by
  obtain ⟨hRT, hPR, hSP, -, -⟩ := id hG
  -- the lasso pays at most `R`
  have hvR : payoff₁ G (posM B pol) B ≤ G.R := by
    apply payoff₁_le
    intro t
    rw [stream₁_posM, hm]
    cases B.out ((fstep B pol)^[t] B.init) <;> simp [Game.u] <;> linarith
  -- the all-D floor
  have hfl := hBR.floor (by linarith : G.P ≤ G.T)
  rw [hsz] at hfl
  have hK : (2 : ℝ) ≤ B.size := by exact_mod_cast hk
  have hvP : G.P < payoff₁ G A B := by
    have : 0 < ((B.size : ℝ) - 1) * c := mul_pos (by linarith) hc
    linarith
  -- against all-D, every window of `|B|` rounds meets a C-output state
  have hwin : ∀ t, ∃ i < B.size, B.out (zD B (t + i)) = .C := by
    intro t
    by_contra hcon
    push Not at hcon
    have hD : ∀ i < B.size, B.out (zD B (t + i)) = .D := by
      intro i hi
      have := hcon i hi
      cases h : B.out (zD B (t + i))
      · exact absurd h this
      · rfl
    have hzf : ∀ i, i ≤ B.size → zD B (t + i) = (fstep B pol)^[i] (zD B t) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← Nat.add_assoc, zD_succ, ih (by omega), Function.iterate_succ_apply']
        show B.trans _ Act.D = B.trans _ (pol _)
        rw [hm, ← ih (by omega), hD i (by omega)]
    by_cases hinj : Function.Injective (fun i : Fin B.size => zD B (t + i))
    · have hbij : Function.Bijective (fun i : Fin B.size => zD B (t + i)) := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hinj, by rw [Fintype.card_fin]; rfl⟩
      obtain ⟨y, hy⟩ := out_nonconst hG hc hBR hsz hk .D
      obtain ⟨i, hi⟩ := hbij.2 y
      have : B.out y = .D := by rw [← hi]; exact hD i i.2
      exact hy this
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      obtain ⟨s, hs⟩ := orbit_full hG hc hBR hsz hk pol hv (zD B t)
      have hF : ∀ a, a ≤ B.size → (fstep B pol)^[s + a] B.init = zD B (t + a) := by
        intro a ha
        rw [hzf a ha, ← hs, ← Function.iterate_add_apply, Nat.add_comm s a]
      have key : ∀ i j : ℕ, i < j → j < B.size → zD B (t + i) = zD B (t + j) → False := by
        intro i j hij hj heq
        have hFij : (fstep B pol)^[s + i] B.init = (fstep B pol)^[s + j] B.init := by
          rw [hF i (by omega), hF j (by omega), heq]
        have hout : ∀ n, s + i ≤ n → B.out ((fstep B pol)^[n] B.init) = .D := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            intro hn
            by_cases hnj : n < s + j
            · obtain ⟨r, rfl⟩ : ∃ r, n = s + i + r := ⟨n - (s + i), by omega⟩
              rw [show s + i + r = s + (i + r) by omega, hF (i + r) (by omega)]
              exact hD (i + r) (by omega)
            · have e : (fstep B pol)^[n] B.init = (fstep B pol)^[n - (j - i)] B.init := by
                obtain ⟨q, rfl⟩ : ∃ q, n = q + (s + j) := ⟨n - (s + j), by omega⟩
                have h2 : q + (s + j) - (j - i) = q + (s + i) := by omega
                rw [h2, Function.iterate_add_apply, Function.iterate_add_apply (fstep B pol) q (s + i),
                  hFij]
              rw [e]
              exact ih _ (by omega) (by omega)
        have hP : payoff₁ G (posM B pol) B = payoff₁ G (constM .D) (constM .D) :=
          payoff₁_congr (s + i) (fun n hn => by rw [stream₁_posM, hm, hout n hn]; rfl)
        have hP2 : payoff₁ G (constM .D) (constM .D) = G.P :=
          payoff_one_one (constM_size .D) (constM_size .D)
        linarith
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
      · exact key i j h j.2 heq
      · exact key j i h i.2 heq.symm
  -- hence all-D earns at least `((|B| - 1) P + T) / |B|`
  have hblock : ∀ n, ((B.size : ℝ) - 1) * G.P + G.T ≤
      ∑ i ∈ range B.size, stream₁ G (constM .D) B (n + i) := by
    intro n
    obtain ⟨i0, hi0, hC⟩ := hwin n
    refine block_sum_ge _ _ _ _ _ ?_ i0 hi0 ?_
    · intro i
      show G.P ≤ G.u Act.D (B.out (run (constM Act.D) B i).2)
      cases B.out (run (constM Act.D) B i).2 <;> simp [Game.u] <;> linarith
    · show G.u Act.D (B.out (run (constM Act.D) B (n + i0)).2) = G.T
      rw [run_constD_snd, hC]
      rfl
  obtain ⟨m, p, hp, hper⟩ := exists_run_period (constM .D) B
  have hsp : SPer (stream₁ G (constM .D) B) m p :=
    ⟨hp, fun t ht => by unfold stream₁; rw [hper t ht]⟩
  have hsp' := hsp.mul (k := B.size) (by omega)
  have hD1 : payoff₁ G (constM .D) B = winAvg (stream₁ G (constM .D) B) m (p * B.size) :=
    payoff₁_eq hsp'
  have hsum := sum_blocks_ge (stream₁ G (constM .D) B) m B.size _ hblock p
  have hallD : ((B.size : ℝ) - 1) * G.P + G.T ≤ (B.size : ℝ) * payoff₁ G (constM .D) B := by
    rw [hD1, winAvg]
    have hpk : (0 : ℝ) < ((p * B.size : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp (by omega)
    rw [mul_div_assoc', le_div_iff₀ hpk]
    push_cast
    have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ B.size by positivity)
    linarith
  -- compare utilities
  have hbr := hBR (constM .D)
  rw [constM_size, hsz] at hbr
  push_cast at hbr
  have hvR' : payoff₁ G A B ≤ G.R := by rw [← hv]; exact hvR
  unfold g
  have hk1 : ((B.size - 1 : ℕ) : ℝ) = (B.size : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hk1, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  have h5 : c * ((B.size : ℝ) - 1) ≤ G.R - payoff₁ G (constM .D) B := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ B.size by positivity)
  linarith

theorem comp_of_max (hg : ∀ N : ℕ, 1 ≤ N → g G N < c) (pol : B.Q → Act)
    (hv : payoff₁ G (posM B pol) B = payoff₁ G A B) : ∀ y, pol y ≠ B.out y := by
  rcases match_or_comp hG hc hBR hsz hk pol hv with hm | hm
  · exfalso
    have h1 := matching_bound hG hc hBR hsz hk pol hv hm
    have h2 := hg (B.size - 1) (by omega)
    linarith
  · exact hm

theorem recurrent_comp (hg : ∀ N : ℕ, 1 ≤ N → g G N < c) :
    ∃ m, ∀ t, m ≤ t → A.out (run A B t).1 ≠ B.out (run A B t).2 := by
  obtain ⟨W, m, hWe, hWr, hWpay⟩ := play_walk G A B
  have H : ∀ W' : CWalk B, W'.Simple → (∀ t, Reach B (W'.e t).1) →
      W'.wt G ≤ W'.L * payoff₁ G A B := by
    intro W' hs hr
    obtain ⟨pol, hpol, -⟩ := simple_realize G W' hs hr
    have h1 := hBR.payoff_le hc.le (posM B pol) (by have := posM_size_le B pol; omega)
    have hL : (0 : ℝ) ≤ W'.L := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right h1 hL
    rw [← hpol]
    linarith
  have hcw := (cw_bound G (payoff₁ G A B) H W hWr).2 (by rw [← hWpay]; ring)
  refine ⟨m, fun t ht => ?_⟩
  obtain ⟨W', hs', hr', hwt', s, hes⟩ := hcw (t - m)
  obtain ⟨pol, hpay, hag⟩ := simple_realize G W' hs' hr'
  have hL : (0 : ℝ) < W'.L := by exact_mod_cast W'.pos
  have hv : payoff₁ G (posM B pol) B = payoff₁ G A B := by
    have : payoff₁ G (posM B pol) B * W'.L = payoff₁ G A B * W'.L := by rw [hpay, hwt']; ring
    exact mul_right_cancel₀ hL.ne' this
  have hne := comp_of_max hG hc hBR hsz hk hg pol hv (W'.e s).1
  rw [hag s, hes, hWe, show m + (t - m) = t by omega] at hne
  exact hne

end Classify

end PDStateCost
