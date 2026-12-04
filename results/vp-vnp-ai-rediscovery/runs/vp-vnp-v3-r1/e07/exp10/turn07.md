```lean
private theorem pencil_pow_linear (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

theorem pencil_attainable (m d : ℕ) (hmin : m ≤ d) (hmax : d < 2 ^ m) :
    ∃ f : Fin m → Fin m, (∑ i, (2 : ℕ) ^ (f i : ℕ)) = d := by
  induction m generalizing d with
  | zero =>
    refine ⟨id, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    simpa only [pow_zero, Nat.lt_one_iff] using hmax |>.symm
  | succ m ih =>
    have extend (k : Fin (m + 1)) (lo : m + 2 ^ (k : ℕ) ≤ d)
        (hi : d < 2 ^ m + 2 ^ (k : ℕ)) :
        ∃ f : Fin (m + 1) → Fin (m + 1), (∑ i, (2 : ℕ) ^ (f i : ℕ)) = d := by
      obtain ⟨f, hf⟩ := ih (d - 2 ^ (k : ℕ)) (by omega) (by omega)
      refine ⟨Fin.cases k (fun i => (f i).castSucc), ?_⟩
      rw [Fin.sum_univ_succ]
      change 2 ^ (k : ℕ) + (∑ i : Fin m, (2 : ℕ) ^ (f i : ℕ)) = d
      rw [hf]
      omega
    by_cases hsmall : d < 2 ^ m + 1
    · exact extend 0 (by simpa using hmin) (by simpa using hsmall)
    by_cases hlarge : m + 2 ^ m ≤ d
    · exact extend (Fin.last m) (by simpa using hlarge)
        (by simpa only [Fin.val_last, pow_succ, mul_two] using hmax)
    cases m with
    | zero =>
      simp only [pow_zero, Nat.zero_add] at hlarge
      omega
    | succ t =>
      have ht := pencil_pow_linear t
      have hp : (2 : ℕ) ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ, mul_two]
      exact extend ⟨t, by omega⟩
        (by change t + 1 + 2 ^ t ≤ d; omega)
        (by change d < 2 ^ (t + 1) + 2 ^ t; omega)

theorem pencil_moment_end {R : Type*} [CommRing R] (s b : ℕ) (z w : Fin s → R)
    (h : ∀ k < s, (∑ i, w i * z i ^ (b + k)) = 0) :
    (∑ i, w i * z i ^ (b + s)) = 0 := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    let M (k : ℕ) := ∑ i : Fin (s + 1), w i * z i ^ (b + k)
    let v (i : Fin s) := w i.succ * (z i.succ - z 0)
    let D (k : ℕ) := ∑ i : Fin s, v i * z i.succ ^ (b + k)
    have hd (k : ℕ) : D k = M (k + 1) - M k * z 0 := by
      calc
        D k = ∑ i : Fin (s + 1), (w i * (z i - z 0)) * z i ^ (b + k) := by
          rw [Fin.sum_univ_succ]
          simp [D, v]
        _ = ∑ i : Fin (s + 1),
              (w i * z i ^ (b + (k + 1)) - (w i * z i ^ (b + k)) * z 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Nat.add_assoc, pow_succ]
          ring
        _ = _ := by simp only [M, Finset.sum_sub_distrib, Finset.sum_mul]
    have hz : D s = 0 := ih (b := b) (z := fun i => z i.succ) (w := v) (by
      intro k hk
      change D k = 0
      rw [hd, show M (k + 1) = 0 from h _ (by omega),
        show M k = 0 from h _ (by omega), zero_mul, sub_zero])
    rw [hd, show M s = 0 from h _ (by omega), zero_mul, sub_zero] at hz
    exact hz

theorem pencil_scalar_probe_lower {R : Type*} [CommRing R] [Nontrivial R]
    (m s : ℕ) (z w : Fin s → R)
    (h : ∀ f : Fin m → Fin m,
      (∑ i, w i * z i ^ (∑ j, (2 : ℕ) ^ (f j : ℕ))) =
        if (∑ j, (2 : ℕ) ^ (f j : ℕ)) = 2 ^ m - 1 then 1 else 0) :
    2 ^ m - m ≤ s := by
  by_contra! hsmall
  let D := 2 ^ m - 1
  let b := D - s
  have hp : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
  have hb : b + s = D := by dsimp [b, D]; omega
  have hm : m ≤ b := by dsimp [b, D]; omega
  have hmom (d : ℕ) (hl : m ≤ d) (hu : d ≤ D) :
      (∑ i, w i * z i ^ d) = if d = D then 1 else 0 := by
    obtain ⟨f, hf⟩ := pencil_attainable m d hl (by dsimp [D] at hu; omega)
    simpa only [hf, D] using h f
  have hz := pencil_moment_end s b z w (by
    intro k hk
    rw [hmom _ (by omega) (by omega), if_neg (by omega : b + k ≠ D)])
  rw [hb, hmom D (by omega) le_rfl, if_pos rfl] at hz
  exact one_ne_zero hz
```
