```lean
noncomputable def signedOrbitEnergy
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : H →L[ℂ] ℂ) : ℕ → H → ℝ
  | 0, v => (f v).re ^ 2 + (f v).im ^ 2
  | n + 1, v =>
    (signedOrbitEnergy T f n (v + T v) + signedOrbitEnergy T f n (v - T v)) / 2

theorem invariant_iff_polynomial_signed_energy_subsequence
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M) ↔
    ∃ (x : H) (f : H →L[ℂ] ℂ) (d : ℕ) (C : ℝ),
      x ≠ 0 ∧ f ≠ 0 ∧ 0 ≤ C ∧ ∀ N : ℕ, ∃ n ≥ N,
        signedOrbitEnergy T f n x ≤ C * ((n : ℝ) + 1) ^ d := by
  classical
  constructor
  · rintro ⟨M, hc, hb, ht, hi⟩
    obtain ⟨x, hxM, hx⟩ : ∃ x ∈ M, x ≠ (0 : H) := by
      by_contra! hall
      exact hb (le_antisymm (fun y hy => by simpa using hall y hy) bot_le)
    obtain ⟨u, hu⟩ : ∃ u : H, u ∉ M := by
      by_contra! hall
      exact ht (le_antisymm le_top (fun y _ => hall y))
    obtain ⟨f, hfu, hfM⟩ := normalized_annihilator_of_notMem M hc u hu
    have hf : f ≠ 0 := by
      intro h
      simp [h] at hfu
    have hz (n : ℕ) : ∀ v ∈ M, signedOrbitEnergy T f n v = 0 := by
      induction n with
      | zero =>
        intro v hv
        have h : f v = 0 := hfM hv
        simp [signedOrbitEnergy, h]
      | succ n ih =>
        intro v hv
        rw [signedOrbitEnergy, ih _ (M.add_mem hv (hi _ hv)),
          ih _ (M.sub_mem hv (hi _ hv))]
        norm_num
    exact ⟨x, f, 0, 0, hx, hf, le_rfl, fun N => ⟨N, le_rfl, by simp [hz N x hxM]⟩⟩
  · rintro ⟨x, f, d, C, hx, hf, hC, hbound⟩
    by_cases hcyc : orbitClosure T x = ⊤
    case neg => exact (exists_invariant_iff_exists_noncyclic T).mpr ⟨x, hx, hcyc⟩
    let E := signedOrbitEnergy T f
    have baseE (v : H) : E 0 v = (f v).re ^ 2 + (f v).im ^ 2 := rfl
    have recE (n : ℕ) (v : H) :
        E (n + 1) v = (E n (v + T v) + E n (v - T v)) / 2 := rfl
    have step (n : ℕ) (v : H) : E (n + 1) v = E n v + E n (T v) := by
      induction n generalizing v with
      | zero =>
        rw [recE 0 v]
        simp only [baseE, map_add, map_sub, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im]
        ring
      | succ n ih =>
        rw [recE (n + 1) v, ih (v + T v), ih (v - T v), recE n v, recE n (T v)]
        simp only [map_add, map_sub]
        ring
    have posE (n : ℕ) (v : H) : 0 ≤ E n v := by
      induction n generalizing v with
      | zero => rw [baseE]; positivity
      | succ n ih => rw [step]; exact add_nonneg (ih _) (ih _)
    have monoE (v : H) : Monotone (fun n => E n v) := by
      apply monotone_nat_of_le_succ
      intro n
      change E n v ≤ E (n + 1) v
      rw [step]
      exact le_add_of_nonneg_right (posE _ _)
    have block (n s : ℕ) (v : H) : (n : ℝ) * E s (T v) ≤ E (s + n) v := by
      induction n with
      | zero => simpa using posE s v
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, show s + n.succ = (s + n) + 1 by omega,
          step (s + n) v]
        exact add_le_add ih (monoE (T v) (show s ≤ s + n by omega))
    -- Each block of n signs contributes a factor n to the energy of the next iterate.
    have grow (k n t : ℕ) (v : H) :
        (n : ℝ) ^ k * E t (((T : H → H)^[k]) v) ≤ E (t + k * n) v := by
      induction k generalizing v with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (T v)) (by positivity : 0 ≤ (n : ℝ))).trans
          (block n (t + k * n) v)
    let k := d + 1
    let y := ((T : H → H)^[k]) x
    have hzero (t : ℕ) : E t y = 0 := by
      apply le_antisymm _ (posE t y)
      by_contra! hp
      let K : ℝ := (t : ℝ) + 2 * (k : ℝ)
      obtain ⟨n₀, hlarge⟩ := exists_nat_gt (max 1 (C * K ^ d / E t y))
      obtain ⟨N, hN₀, hN⟩ := hbound (t + k * n₀)
      let n := (N - t) / k
      have hk : 0 < k := Nat.succ_pos d
      have hsplit : (N - t) % k + k * n = N - t := Nat.mod_add_div _ _
      have hrem := Nat.mod_lt (N - t) hk
      have hlow : t + k * n ≤ N := by omega
      have hhigh : N + 1 ≤ t + k * n + k := by omega
      have hnn : n₀ ≤ n := by
        by_contra! h
        have hh := Nat.mul_le_mul_left k (show n + 1 ≤ n₀ by omega)
        rw [Nat.mul_succ] at hh
        omega
      have hnn' : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
      have hn1 : 1 ≤ (n : ℝ) := (le_max_left _ _).trans (hlarge.le.trans hnn')
      have hbig : C * K ^ d < (n : ℝ) * E t y :=
        (div_lt_iff₀ hp).mp (((le_max_right _ _).trans_lt hlarge).trans_le hnn')
      have hs : (N : ℝ) + 1 ≤ K * (n : ℝ) := by
        have hh : (N : ℝ) + 1 ≤ (t : ℝ) + (k : ℝ) * (n : ℝ) + (k : ℝ) := by
          exact_mod_cast hhigh
        apply hh.trans
        dsimp only [K]
        nlinarith only [mul_nonneg (show 0 ≤ (t : ℝ) + (k : ℝ) by positivity)
          (sub_nonneg.mpr hn1)]
      have hlo : (n : ℝ) ^ (d + 1) * E t y ≤ E N x :=
        (grow k n t x).trans (monoE x hlow)
      have hup := (hlo.trans hN).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs d) hC)
      rw [pow_succ, mul_pow] at hup
      have hh := mul_lt_mul_of_pos_left hbig (pow_pos (zero_lt_one.trans_le hn1) d)
      linarith only [hup, hh]
    have htail (j : ℕ) : f (((T : H → H)^[j]) y) = 0 := by
      have hz : E 0 (((T : H → H)^[j]) y) ≤ 0 := by
        simpa only [Nat.cast_one, one_pow, one_mul, Nat.zero_add, Nat.mul_one, hzero]
          using grow j 1 0 y
      rw [baseE] at hz
      have part (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 0) : a = 0 := by
        by_contra hn
        linarith [sq_pos_of_ne_zero hn, sq_nonneg b]
      exact Complex.ext (part _ _ hz) (part _ _ (by linarith only [hz]))
    let W : Prop := ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M
    have descend (r : ℕ) (l : H →L[ℂ] ℂ) (hl : l ≠ 0)
        (ht : ∀ j : ℕ, l (((T : H → H)^[j]) (((T : H → H)^[r]) x)) = 0) : W := by
      induction r generalizing l with
      | zero =>
        have hker : orbitClosure T x ≤ LinearMap.ker l.toLinearMap :=
          orbitClosure_le_of_iterates_mem T x _ l.isClosed_ker (fun j => ht j)
        rw [hcyc] at hker
        apply False.elim
        apply hl
        apply ContinuousLinearMap.ext
        intro v
        exact hker (show v ∈ (⊤ : Submodule ℂ H) from trivial)
      | succ r ih =>
        by_cases he : l.comp T = 0
        · refine ⟨LinearMap.ker l.toLinearMap, l.isClosed_ker, ?_, ?_, ?_⟩
          · intro h
            exact hdim (FiniteDimensional.of_injective l.toLinearMap (LinearMap.ker_eq_bot.mp h))
          · intro h
            apply hl
            apply ContinuousLinearMap.ext
            intro v
            have hv : v ∈ LinearMap.ker l.toLinearMap := by rw [h]; trivial
            exact hv
          · intro v _
            exact congrArg (fun A : H →L[ℂ] ℂ => A v) he
        · apply ih (l.comp T) he
          intro j
          change l (T (((T : H → H)^[j]) (((T : H → H)^[r]) x))) = 0
          rw [← Function.iterate_succ_apply' (T : H → H) j,
            Function.iterate_succ_apply (T : H → H) j]
          simpa only [Function.iterate_succ_apply' (T : H → H) r] using ht j
    exact descend k f hf htail
```
