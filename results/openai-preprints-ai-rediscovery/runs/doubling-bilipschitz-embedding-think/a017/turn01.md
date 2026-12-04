```lean
/-- A packing barrier to iterating the routed-fork dimension drop. At each
stage it suffices to refine one arm incident to the marked point of the copy.
Even if the refinements are not collinear, their detours telescope, giving
one new separated point at the same relative scale as the inherited packing. -/
theorem iterated_tip_refinement_packing
    (n b : ℕ) (S : ℕ → Set RealL2) (o : ∀ i, S i)
    (f : ∀ i, S i → S (i+1)) (s r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i)
    (hscale : ∀ i < n, 0 < s i ∧ r (i+1) = s i * r i)
    (hf : ∀ i < n, ∀ x y : S i, dist (f i x) (f i y) = s i * dist x y)
    (ho : ∀ i < n, f i (o i) = o (i+1))
    (v : ∀ i, ℕ → S (i+1)) (q : ∀ i, S (i+1))
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ i < n, 0 ≤ ε i)
    (hbudget : ∀ i < n, ∀ x : S i,
      (1 + 4 * ε i) * dist (v i 0) (o (i+1)) + dist (f i x) (q i) ≤
        dist (v i 0) (q i) + r (i+1))
    (hreach : ∀ i < n,
      2 * r (i+1) ≤ dist (v i 0) (o (i+1)) ∧
      dist (v i (m i)) (o (i+1)) < 8 * r (i+1))
    (hstep : ∀ i < n, ∀ j < m i,
      dist (v i j) (o (i+1)) ≤ 4 * dist (v i (j+1)) (o (i+1)) ∧
      4 * dist (v i (j+1)) (o (i+1)) ≤ 3 * dist (v i j) (o (i+1)) ∧
      dist (v i j) (v i (j+1)) + dist (v i (j+1)) (o (i+1)) ≤
        (1 + ε i) * dist (v i j) (o (i+1)))
    (hb : DoublingAtMost (S n) b) :
    n + 1 ≤ b ^ 4 := by
  classical
  have escape (i : ℕ) (hi : i < n) :
      ∃ z : S (i+1), dist z (o (i+1)) < 8 * r (i+1) ∧
        ∀ x : S i, r (i+1) ≤ dist z (f i x) := by
    let d (j : ℕ) := dist (v i j) (o (i+1))
    have tel (j : ℕ) (hj : j ≤ m i) :
        dist (v i 0) (v i j) + (1 + 4 * ε i) * d j ≤
          (1 + 4 * ε i) * d 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj' : j < m i := by omega
        obtain ⟨_, hshrink, hleg⟩ := hstep i hi j hj'
        have hreserve := mul_le_mul_of_nonneg_left hshrink (hε i hi)
        have H := ih hj'.le
        dsimp only [d] at H ⊢
        nlinarith only [H, hreserve, hleg,
          dist_triangle (v i 0) (v i j) (v i (j+1))]
    have E : ∃ j : ℕ, d j < 8 * r (i+1) := ⟨m i, (hreach i hi).2⟩
    let j := Nat.find E
    have hj : j ≤ m i := Nat.find_min' E (hreach i hi).2
    have hlt : d j < 8 * r (i+1) := Nat.find_spec E
    have hlo : 2 * r (i+1) ≤ d j := by
      by_cases hz : j = 0
      · rw [hz]
        exact (hreach i hi).1
      · have hk : j - 1 < j := by omega
        have hprev : 8 * r (i+1) ≤ d (j-1) :=
          le_of_not_gt (Nat.find_min E hk)
        have hrel := (hstep i hi (j-1) (by omega)).1
        change d (j-1) ≤ 4 * d (j-1+1) at hrel
        rw [show j-1+1 = j by omega] at hrel
        linarith only [hprev, hrel]
    refine ⟨v i j, hlt, ?_⟩
    intro x
    have H := tel j hj
    have hz := mul_nonneg (hε i hi)
      (dist_nonneg : 0 ≤ dist (v i j) (o (i+1)))
    dsimp only [d] at H hlo
    nlinarith only [H, hlo, hz, hbudget i hi x,
      dist_triangle (v i 0) (v i j) (q i),
      dist_triangle (v i j) (f i x) (q i)]
  have pack (i : ℕ) (hi : i ≤ n) :
      ∃ p : Fin (i+1) → S i,
        (∀ t, dist (p t) (o i) < 8 * r i) ∧
        (∀ t u, t ≠ u → r i ≤ dist (p t) (p u)) := by
    induction i with
    | zero =>
      refine ⟨fun _ => o 0, ?_, ?_⟩
      · intro t
        simpa only [dist_self] using
          (mul_pos (by norm_num : (0 : ℝ) < 8) (hr 0))
      · intro t u h
        exact (h (Subsingleton.elim t u)).elim
    | succ i ih =>
      have hi' : i < n := by omega
      obtain ⟨p, hball, hsep⟩ := ih hi'.le
      obtain ⟨z, hz, hfar⟩ := escape i hi'
      let g : Fin ((i+1)+1) → S (i+1) := Fin.cases z (fun t => f i (p t))
      have g0 : g 0 = z := by simp [g]
      have gs (t : Fin (i+1)) : g t.succ = f i (p t) := by simp [g]
      refine ⟨g, ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ (fun a => ?_) t
        · simpa only [g0] using hz
        · rw [gs, ← ho i hi', hf i hi', (hscale i hi').2]
          nlinarith only [mul_lt_mul_of_pos_left (hball a) (hscale i hi').1]
      · intro t u
        refine Fin.cases ?_ (fun a => ?_) t
        · refine Fin.cases ?_ (fun c => ?_) u
          · exact fun h => (h rfl).elim
          · intro _
            simpa only [g0, gs] using hfar (p c)
        · refine Fin.cases ?_ (fun c => ?_) u
          · intro _
            simpa only [gs, g0, dist_comm (f i (p a)) z] using hfar (p a)
          · intro h
            have hac : a ≠ c := fun he => h (congrArg Fin.succ he)
            simpa only [gs, hf i hi', (hscale i hi').2] using
              mul_le_mul_of_nonneg_left (hsep a c hac) (hscale i hi').1.le
  obtain ⟨p, hball, hsep⟩ := pack n le_rfl
  have H := prism_pack_labels hb p (r n / 2) (half_pos (hr n)) 4 (o n) Finset.univ
    (fun t _ => by linarith only [hball t])
    (fun t _ u _ htu => by linarith only [hsep t u htu])
  simpa using H
```
