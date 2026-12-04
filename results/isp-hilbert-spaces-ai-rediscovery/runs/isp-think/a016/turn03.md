```lean
theorem hilbert_columns_for_norm_limit_of_polynomials
    {X K : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S A : X →L[ℂ] X) (U : X →L[ℂ] K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ,
      ‖Polynomial.aeval S p - A‖ < ε)
    (g : ℕ → ℝ) (hg : ∀ n, 0 < g n) :
    ∃ (c : ℝ) (p : ℕ → Polynomial ℂ) (J : List ℕ → X →L[ℂ] K),
      0 < c ∧ J [] = U ∧ Summable (fun w => ‖J w‖ ^ 2) ∧
      (∀ w x, J (0 :: w) x = (c : ℂ) • J w (S x)) ∧
      ∀ n w x, J ((n + 1) :: w) x =
        (g n : ℂ) • J w ((Polynomial.aeval S (p n) - A) x) := by
  classical
  -- In the square-sum norm of the columns, deleting a first letter is a
  -- contraction. Thus S stays bounded and the nth polynomial error has
  -- operator norm at most 1 / g n, even after Hilbert completion.
  let c : ℝ := (2 * (‖S‖ + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c * (2 * (‖S‖ + 1)) = 1 :=
    inv_mul_cancel₀ (by positivity : 2 * (‖S‖ + 1) ≠ 0)
  let b (n : ℕ) : ℝ := 2 ^ (n + 1 + 1) * g n
  have hb (n : ℕ) : 0 < b n :=
    mul_pos (pow_pos (by norm_num) _) (hg n)
  choose p hp using fun n : ℕ => happrox (1 / b n) (one_div_pos.mpr (hb n))
  let R : ℕ → X →L[ℂ] X
    | 0 => (c : ℂ) • S
    | n + 1 => (g n : ℂ) • (Polynomial.aeval S (p n) - A)
  have hnorm (s : ℝ) (hs : 0 < s) : ‖(s : ℂ)‖ = s := by
    simp [abs_of_pos hs]
  have hR (i : ℕ) : (2 : ℝ) ^ (i + 1) * ‖R i‖ ≤ 1 := by
    cases i with
    | zero =>
      change (2 : ℝ) ^ 1 * ‖(c : ℂ) • S‖ ≤ 1
      rw [pow_one, norm_smul, hnorm c hc]
      nlinarith only [hc', hc.le]
    | succ n =>
      change (2 : ℝ) ^ (n + 1 + 1) *
        ‖(g n : ℂ) • (Polynomial.aeval S (p n) - A)‖ ≤ 1
      rw [norm_smul, hnorm _ (hg n)]
      calc
        _ = ‖Polynomial.aeval S (p n) - A‖ * b n := by dsimp [b]; ring
        _ ≤ 1 := ((lt_div_iff₀ (hb n)).mp (hp n)).le

  -- A nonempty word has a positive binary code. Its initial letter is the
  -- multiplicity of 2 in that code; the odd part recovers the tail.
  let push (i k : ℕ) := 2 ^ i * (2 * k + 1)
  have hpos (i k : ℕ) : 0 < push i k := by dsimp [push]; positivity
  have hunique (i j k l : ℕ) (h : push i k = push j l) : i = j ∧ k = l := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero =>
        have he : 2 * k + 1 = 2 * l + 1 := by simpa [push] using h
        exact ⟨rfl, by omega⟩
      | succ j =>
        have he : 2 * k + 1 = 2 * (2 ^ j * (2 * l + 1)) := by
          simpa [push, pow_succ', mul_assoc] using h
        omega
    | succ i ih =>
      cases j with
      | zero =>
        have he : 2 * (2 ^ i * (2 * k + 1)) = 2 * l + 1 := by
          simpa [push, pow_succ', mul_assoc] using h
        omega
      | succ j =>
        have he : 2 * push i k = 2 * push j l := by
          simpa [push, pow_succ', mul_assoc] using h
        have hsmall : push i k = push j l := by omega
        obtain ⟨hij, hkl⟩ := ih j hsmall
        exact ⟨congrArg Nat.succ hij, hkl⟩
  let code : List ℕ → ℕ := List.foldr push 0
  have hinj : Function.Injective code := by
    intro u v huv
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => rfl
      | cons j v => exact ((hpos j (code v)).ne' huv.symm).elim
    | cons i u ih =>
      cases v with
      | nil => exact ((hpos i (code u)).ne' huv).elim
      | cons j v =>
        obtain ⟨hij, ht⟩ := hunique i j (code u) (code v) huv
        have he : u = v := by apply ih; exact ht
        rw [hij, he]
  have hpush (i k : ℕ) : push i k + 1 ≤ 2 ^ (i + 1) * (k + 1) := by
    have hi : 1 ≤ (2 : ℕ) ^ i := Nat.succ_le_of_lt (by positivity)
    dsimp [push]
    rw [pow_succ]
    nlinarith only [hi]

  let J : List ℕ → X →L[ℂ] K :=
    List.foldr (fun i (F : X →L[ℂ] K) => F.comp (R i)) U
  have hJ (w : List ℕ) : ((code w : ℝ) + 1) * ‖J w‖ ≤ ‖U‖ := by
    induction w with
    | nil => simp [code, J]
    | cons i w ih =>
      change ((push i (code w) : ℝ) + 1) * ‖(J w).comp (R i)‖ ≤ ‖U‖
      have hk : ((push i (code w) : ℝ) + 1) ≤
          (2 : ℝ) ^ (i + 1) * ((code w : ℝ) + 1) := by
        exact_mod_cast hpush i (code w)
      calc
        _ ≤ ((2 : ℝ) ^ (i + 1) * ((code w : ℝ) + 1)) * (‖J w‖ * ‖R i‖) :=
          mul_le_mul hk ((J w).opNorm_comp_le (R i)) (norm_nonneg _) (by positivity)
        _ = (((code w : ℝ) + 1) * ‖J w‖) * ((2 : ℝ) ^ (i + 1) * ‖R i‖) := by ring
        _ ≤ ‖U‖ * 1 := mul_le_mul ih (hR i) (by positivity) (norm_nonneg _)
        _ = ‖U‖ := mul_one _
  have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    first
    | exact Real.summable_one_div_nat_pow.mpr (by norm_num)
    | simpa only [one_div] using
        (Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide))
    | exact?
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hnat
  have hsum : Summable (fun w : List ℕ => ‖J w‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
      ((hshift.comp_injective hinj).mul_left (‖U‖ ^ 2))
    intro w
    have hle : ‖J w‖ ≤ ‖U‖ / ((code w : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact hJ w
    simpa [Function.comp_def, div_pow, div_eq_mul_inv] using
      pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨c, p, J, hc, rfl, hsum, ?_, ?_⟩
  · intro w x
    change J w ((c : ℂ) • S x) = _
    exact map_smul (J w) _ _
  · intro n w x
    change J w ((g n : ℂ) • (Polynomial.aeval S (p n) - A) x) = _
    exact map_smul (J w) _ _
```
