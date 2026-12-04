```lean
noncomputable def coneScore {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * cubeCoord x i

private noncomputable def tcWalk {n : ℕ} (x : Cube n) : ℝ := ∑ i, cubeCoord x i

private theorem tc_walk_cons {n : ℕ} (s : Bool) (x : Cube n) :
    tcWalk (Fin.cons s x) = (if s then (1 : ℝ) else -1) + tcWalk x := by
  simp [tcWalk, Fin.sum_univ_succ, cubeCoord]

private noncomputable def tcWin (r : ℕ) (z : ℝ) : ℝ :=
  if -(r : ℝ)-1 ≤ z ∧ z < (r : ℝ)+1 then 1 else 0

private noncomputable def tcCap (n r : ℕ) : ℝ := ∑ x : Cube n, tcWin r (tcWalk x)

private theorem tc_cap_base (r : ℕ) : tcCap 0 r = 1 := by
  have hr : (0 : ℝ) ≤ r := by positivity
  have hw : tcWin r 0 = 1 := if_pos ⟨by linarith, by linarith⟩
  simp [tcCap, tcWalk, Cube, hw]

private theorem tc_cap_split (n r : ℕ) :
    tcCap (n+1) r =
      ∑ x : Cube n, (tcWin r (-1 + tcWalk x) + tcWin r (1 + tcWalk x)) := by
  classical
  unfold tcCap
  rw [← (blockSplitCube n).sum_comp (fun x : Cube (n+1) => tcWin r (tcWalk x)),
    Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, tcWin r (tcWalk (Fin.cons s x))) = _
  rw [Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [tc_walk_cons, Bool.false_eq_true, if_false, if_true] <;> ac_rfl

private theorem tc_cap_zero (n : ℕ) : tcCap (n+1) 0 = tcCap n 1 := by
  rw [tc_cap_split]
  unfold tcCap
  apply Finset.sum_congr rfl
  intro x _
  simp only [tcWin, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> grind

private theorem tc_cap_succ (n r : ℕ) :
    tcCap (n+1) (r+1) = tcCap n ((r+1)+1) + tcCap n r := by
  rw [tc_cap_split]
  unfold tcCap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hr : (0 : ℝ) ≤ r := by positivity
  simp only [tcWin, Nat.cast_add, Nat.cast_one]
  split_ifs <;> grind

private noncomputable def tcCDF (n : ℕ) (t : ℝ) : ℝ :=
  (∑ x : Cube n, thresholdSign (t + tcWalk x)) / (2 : ℝ)^n

private theorem tc_cdf_step (n : ℕ) (t : ℝ) :
    tcCDF (n+1) t = (tcCDF n (t-1) + tcCDF n (t+1))/2 := by
  classical
  unfold tcCDF
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => thresholdSign (t + tcWalk x)), Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, thresholdSign (t + tcWalk (Fin.cons s x))) / _ = _
  simp_rw [tc_walk_cons, ← add_assoc]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, sub_eq_add_neg, pow_succ]
  field_simp <;> ring

private theorem tc_cap_bound (n : ℕ) :
    tcCap n 0 ≤ (2 : ℝ)^n / Real.sqrt ((n : ℝ)+1) := by
  classical
  let p (_ : Bool) : ℝ := 1/2
  let e (s : Bool) : ℝ := if s then 1 else -1
  have sqsign (t : ℝ) : (thresholdSign t)^2 = 1 := by
    unfold thresholdSign
    split <;> norm_num
  have hs := block_convolution_gain p e
    (by norm_num [p, Fintype.sum_bool]) (by intro s; norm_num [p])
    tcCDF (1/4) (-1) 1 (by norm_num)
    (by intro u; simp [tcCDF, Cube, tcWalk, sqsign])
    (by
      intro k u
      rw [tc_cdf_step, Fintype.sum_bool]
      simp [p, e, sub_eq_add_neg] <;> ring)
    (by
      intro k u
      apply le_of_eq
      rw [tc_cdf_step, Fintype.sum_bool]
      simp only [p, e, Bool.false_eq_true, if_false, if_true, sub_eq_add_neg]
      ring) n 0
  let A := tcCap n 0 / (2 : ℝ)^n
  have hw (z : ℝ) : thresholdSign (1+z) - thresholdSign (-1+z) = 2 * tcWin 0 z := by
    simp only [thresholdSign, tcWin, Nat.cast_zero]
    split_ifs <;> grind
  have hd : tcCDF n 1 - tcCDF n (-1) = 2*A := by
    unfold tcCDF
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [hw, ← Finset.mul_sum]
    dsimp only [A, tcCap]
    ring
  simp only [zero_add] at hs
  rw [hd] at hs
  have hk : 0 < (n : ℝ)+1 := by positivity
  have hab : (A * Real.sqrt ((n : ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith only [hs, sq_nonneg (tcCDF (n+1) 0)]
  have hav : A ≤ 1 / Real.sqrt ((n : ℝ)+1) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hk)).2
    nlinarith only [hab, sq_nonneg (A * Real.sqrt ((n : ℝ)+1) - 1)]
  have hD : 0 < (2 : ℝ)^n := by positivity
  calc
    _ ≤ (1 / Real.sqrt ((n : ℝ)+1)) * (2 : ℝ)^n := (div_le_iff₀ hD).mp hav
    _ = _ := by ring

private noncomputable def tcT {n : ℕ} (a b : Fin n → ℝ) (F : ℝ → ℝ → ℝ)
    (s t : ℝ) : ℝ := ∑ x : Cube n, F (s + coneScore a x) (t + coneScore b x)

private theorem tc_T_step {n : ℕ} (a b : Fin (n+1) → ℝ) (F : ℝ → ℝ → ℝ) (s t : ℝ) :
    tcT a b F s t =
      tcT (fun i => a i.succ) (fun i => b i.succ) F (s-a 0) (t-b 0) +
      tcT (fun i => a i.succ) (fun i => b i.succ) F (s+a 0) (t+b 0) := by
  classical
  have head (w : Fin (n+1) → ℝ) (v : Bool) (x : Cube n) :
      coneScore w (Fin.cons v x) =
        (if v then w 0 else -(w 0)) + coneScore (fun i => w i.succ) x := by
    unfold coneScore
    rw [Fin.sum_univ_succ]
    cases v <;> simp [cubeCoord]
  unfold tcT
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => F (s + coneScore a x) (t + coneScore b x)),
    Fintype.sum_prod_type]
  change (∑ v : Bool, ∑ x : Cube n,
    F (s + coneScore a (Fin.cons v x)) (t + coneScore b (Fin.cons v x))) = _
  rw [Fintype.sum_bool]
  simp only [head, Bool.false_eq_true, if_false, if_true, ← add_assoc, sub_eq_add_neg] <;> ac_rfl

private def tcInc (r : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ j, j < r → u j + 2 ≤ u (j+1)

private def tcUp (r : ℕ) (a : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then u j - a else u r + a

private theorem tc_up_inc {r : ℕ} {u : ℕ → ℝ} {a : ℝ} (hu : tcInc r u) (ha : 1 ≤ a) :
    tcInc (r+1) (tcUp r a u) := by
  intro j hj
  by_cases h : j < r
  · simp only [tcUp, if_pos (show j ≤ r by omega), if_pos (show j+1 ≤ r by omega)]
    linarith [hu j h]
  · have he : j = r := by omega
    subst j
    simp [tcUp] <;> linarith

private theorem tc_peel (G : ℝ → ℝ → ℝ) (r : ℕ) (u v : ℕ → ℝ) (a b : ℝ) :
    (∑ j ∈ Finset.range (r+1), (G (u j-a) (v j-b) + G (u j+a) (v j+b))) =
      (∑ j ∈ Finset.range ((r+1)+1), G (tcUp r a u j) (tcUp r b v j)) +
      ∑ j ∈ Finset.range r, G (u j+a) (v j+b) := by
  have he : (∑ j ∈ Finset.range (r+1), G (tcUp r a u j) (tcUp r b v j)) =
      ∑ j ∈ Finset.range (r+1), G (u j-a) (v j-b) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [tcUp, show j ≤ r by omega]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j => G (tcUp r a u j) (tcUp r b v j)) (r+1), he,
    Finset.sum_range_succ (fun j => G (u j+a) (v j+b)) r]
  simp [tcUp] <;> ring

private theorem tc_paths (F : ℝ → ℝ → ℝ) (M : ℝ)
    (hF : ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
      (∑ j ∈ Finset.range (r+1), F (u j) (v j)) ≤ M) (n : ℕ) :
    ∀ (a b : Fin n → ℝ), (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
        (∑ j ∈ Finset.range (r+1), tcT a b F (u j) (v j)) ≤ tcCap n r * M := by
  induction n with
  | zero =>
    intro a b ha hb r u v hu hv
    simpa [tcT, coneScore, Cube, tc_cap_base] using hF r u v hu hv
  | succ n ih =>
    intro a b ha hb r u v hu hv
    let G := tcT (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) F
    have bound (s : ℕ) (p q : ℕ → ℝ) (hp : tcInc s p) (hq : tcInc s q) :
        (∑ j ∈ Finset.range (s+1), G (p j) (q j)) ≤ tcCap n s * M :=
      ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) s p q hp hq
    have H := bound (r+1) _ _ (tc_up_inc hu (ha 0)) (tc_up_inc hv (hb 0))
    simp_rw [tc_T_step]
    change (∑ j ∈ Finset.range (r+1),
      (G (u j-a 0) (v j-b 0) + G (u j+a 0) (v j+b 0))) ≤ _
    rw [tc_peel]
    cases r with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero, tc_cap_zero] using H
    | succ r =>
      have H' := bound r (fun j => u j+a 0) (fun j => v j+b 0)
        (by intro j hj; dsimp; linarith [hu j (by omega)])
        (by intro j hj; dsimp; linarith [hv j (by omega)])
      rw [tc_cap_succ, add_mul]
      exact add_le_add H H'

private theorem tc_once {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (F : ℝ → ℝ → ℝ) (M : ℝ)
    (hF : ∀ (r : ℕ) (u v : ℕ → ℝ), tcInc r u → tcInc r v →
      (∑ j ∈ Finset.range (r+1), F (u j) (v j)) ≤ M) :
    tcT a b F 0 0 ≤ tcCap n 0 * M := by
  have h := tc_paths F M hF n a b ha hb 0 (fun _ => 0) (fun _ => 0)
    (by intro j hj; omega) (by intro j hj; omega)
  simpa using h

private theorem tc_jump {r : ℕ} {u : ℕ → ℝ} (hu : tcInc r u) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r) : u i + 2 ≤ u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := hu j (by omega)
    by_cases he : i = j
    · simpa [he] using h
    · have hp := ih (by omega) (by omega)
      linarith

private theorem tc_mono {r : ℕ} {u : ℕ → ℝ} (hu : tcInc r u) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : u i ≤ u j := by
  rcases lt_or_eq_of_le hij with h | rfl
  · linarith [tc_jump hu h hj]
  · rfl

private def tcHit (s t p q w z : ℝ) : Prop :=
  -1 ≤ s+p+w ∧ s+p+w < 1 ∧ -1 ≤ t+q-z ∧ t+q-z < 1

private theorem tc_grid (s t : ℝ) (r l : ℕ) (u v w z : ℕ → ℝ)
    (hu : tcInc r u) (hv : tcInc r v) (hw : tcInc l w) (hz : tcInc l z) :
    (∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1),
      @ite ℝ (tcHit s t (u i) (v i) (w j) (z j)) (Classical.propDecidable _) 1 0) ≤ 1 := by
  classical
  let A (i j : ℕ) := tcHit s t (u i) (v i) (w j) (z j)
  change (∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1),
    if A i j then (1 : ℝ) else 0) ≤ 1
  have ni {i i' j j' : ℕ} (h : i < i') (hi' : i' ≤ r) (hj : j ≤ l) (hj' : j' ≤ l)
      (aa : A i j) (bb : A i' j') : False := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := aa
    obtain ⟨b₁,b₂,b₃,b₄⟩ := bb
    by_cases H : j ≤ j'
    · linarith only [a₁,b₂,tc_jump hu h hi',tc_mono hw H hj']
    · linarith only [a₃,b₄,tc_jump hv h hi',tc_mono hz (show j' ≤ j by omega) hj]
  have nj {i j j' : ℕ} (h : j < j') (hj' : j' ≤ l) (aa : A i j) (bb : A i j') : False := by
    obtain ⟨a₁,a₂,a₃,a₄⟩ := aa
    obtain ⟨b₁,b₂,b₃,b₄⟩ := bb
    linarith only [a₁,b₂,tc_jump hw h hj']
  by_cases hex : ∃ i ≤ r, ∃ j ≤ l, A i j
  · obtain ⟨i₀,hi₀,j₀,hj₀,A₀⟩ := hex
    have eqv (i j : ℕ) (hi : i ≤ r) (hj : j ≤ l) : A i j ↔ i = i₀ ∧ j = j₀ := by
      constructor
      · intro B
        have ei : i = i₀ := by
          rcases lt_trichotomy i i₀ with h | h | h
          · exact (ni h hi₀ hj hj₀ B A₀).elim
          · exact h
          · exact (ni h hi hj₀ hj A₀ B).elim
        subst i
        refine ⟨rfl, ?_⟩
        rcases lt_trichotomy j j₀ with h | h | h
        · exact (nj h hj₀ B A₀).elim
        · exact h
        · exact (nj h hj A₀ B).elim
      · rintro ⟨rfl,rfl⟩
        exact A₀
    have hiM : i₀ ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
    have hjM : j₀ ∈ Finset.range (l+1) := Finset.mem_range.mpr (by omega)
    calc
      _ = ∑ j ∈ Finset.range (l+1), if j = j₀ then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        calc
          _ = ∑ i ∈ Finset.range (r+1), if i = i₀ ∧ j = j₀ then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := Finset.mem_range.mp hi
            rw [eqv i j (by omega) (by omega)]
          _ = _ := by by_cases h : j = j₀ <;> simp [h, hiM]
      _ ≤ 1 := by simp [hjM]
  · calc
      _ = ∑ j ∈ Finset.range (l+1), ∑ i ∈ Finset.range (r+1), (0:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        exact if_neg (fun H => hex ⟨i, by omega, j, by omega, H⟩)
      _ ≤ 1 := by simp

/-- A two-row small-ball bound with arbitrary coefficient magnitudes. In the
first group both rows increase; in the second they move in opposite directions.
Each coefficient need only dominate the half-width of its row's window. -/
theorem weighted_two_cone_smallBall {m k : ℕ} (a b : Fin m → ℝ) (c d : Fin k → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (hc : ∀ j, 1 ≤ c j) (hd : ∀ j, 1 ≤ d j) (s t : ℝ) :
    (∑ x : Cube m, ∑ y : Cube k,
      if -1 ≤ s + coneScore a x + coneScore c y ∧ s + coneScore a x + coneScore c y < 1 ∧
         -1 ≤ t + coneScore b x - coneScore d y ∧ t + coneScore b x - coneScore d y < 1
      then (1 : ℝ) else 0) ≤
      ((2 : ℝ)^m / Real.sqrt ((m : ℝ)+1)) * ((2 : ℝ)^k / Real.sqrt ((k : ℝ)+1)) := by
  classical
  let F (p q w z : ℝ) : ℝ := if tcHit s t p q w z then 1 else 0
  let G (p q : ℝ) := tcT c d (F p q) 0 0
  have main : tcT a b G 0 0 ≤ tcCap m 0 * tcCap k 0 := by
    apply tc_once a b ha hb
    intro r u v hu hv
    let L (w z : ℝ) := ∑ i ∈ Finset.range (r+1), F (u i) (v i) w z
    have swap : (∑ i ∈ Finset.range (r+1), G (u i) (v i)) = tcT c d L 0 0 := by
      simp only [G, tcT, L]
      exact Finset.sum_comm
    rw [swap]
    apply (tc_once c d hc hd L 1 ?_).trans (le_of_eq (mul_one _))
    intro l w z hw hz
    exact tc_grid s t r l u v w z hu hv hw hz
  have hnon : 0 ≤ tcCap k 0 := by
    apply Finset.sum_nonneg
    intro x _
    unfold tcWin
    split <;> norm_num
  calc
    _ = tcT a b G 0 0 := by simp [tcT, G, F, tcHit]
    _ ≤ tcCap m 0 * tcCap k 0 := main
    _ ≤ _ := mul_le_mul (tc_cap_bound m) (tc_cap_bound k) hnon (by positivity)
```
