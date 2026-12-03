```lean
def scIter (B v j : ℝ) : ℕ → ℝ
  | 0 => j
  | k+1 => B + v * scIter B v j k

theorem scIter_from_constant (B v : ℝ) (k : ℕ) :
    scIter B v 0 k = B * ∑ t ∈ Finset.range k, v^t := by
  induction k with
  | zero => simp [scIter]
  | succ k ih =>
    rw [scIter, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

theorem scExtractActual {A S ι : Type*} [Fintype A] [Nonempty A] [Fintype ι]
    (join : A → S → S) (J : S → ι → ℝ) (B v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (hstep : ∀ f i, (∑ a, J (join a f) i) =
      (Fintype.card A : ℝ) * (B i + v i * J f i))
    (base : S) (k : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ ℓ : List A, ℓ.length = k ∧
      (∑ i, w i * scIter (B i) (v i) (J base i) k) ≤
        ∑ i, w i * J (ℓ.foldr join base) i := by
  classical
  have one (f : S) (u : ι → ℝ) :
      ∃ a : A, (∑ i, u i * (B i + v i * J f i)) ≤
        ∑ i, u i * J (join a f) i := by
    let V := fun a => ∑ i, u i * J (join a f) i
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    refine ⟨a, ?_⟩
    have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      (Fintype.card A : ℝ) * (∑ i, u i * (B i + v i * J f i)) =
          ∑ i, u i * ∑ b, J (join b f) i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [hstep]
            ring
      _ = ∑ b, V b := by simp only [V, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _b : A, V a := Finset.sum_le_sum fun b hb => ha b hb
      _ = _ := by simp [V]
  induction k generalizing w with
  | zero => exact ⟨[], rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, hval⟩ := ih (fun i => w i * v i) (fun i => mul_nonneg (hw i) (hv i))
    obtain ⟨a, ha⟩ := one (l.foldr join base) w
    refine ⟨a :: l, by simp [hl], ?_⟩
    apply le_trans ?_ ha
    simp only [scIter, mul_add, Finset.sum_add_distrib, ← mul_assoc]
    exact add_le_add le_rfl hval

theorem scFiniteGain (ρ v : ℝ) (k : ℕ)
    (hρ : 0 < ρ) (hv : 0 ≤ v) (hcover : ρ ≤ 1-v)
    (hunion : 1-v ≤ 2*ρ) (hk : 1 ≤ (k : ℝ)*ρ) :
    (1 - Real.exp (-1))/(2*ρ) ≤ ∑ j ∈ Finset.range k, v^j := by
  have he : v ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
  have hpow : v^k ≤ Real.exp (-1) := calc
    v^k ≤ (Real.exp (-ρ))^k := pow_le_pow_left₀ hv he k
    _ = Real.exp ((k : ℝ)*(-ρ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hk])
  have geom (m : ℕ) : (∑ j ∈ Finset.range m, v^j)*(1-v) = 1-v^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have hs : 0 ≤ ∑ j ∈ Finset.range k, v^j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hv j
  have hu := mul_le_mul_of_nonneg_left hunion hs
  rw [geom k] at hu
  apply (div_le_iff₀ (by positivity : 0 < 2*ρ)).2
  linarith only [hu, hpow]

theorem scFiniteExtraction {A S ι : Type*} [Fintype A] [Nonempty A] [Fintype ι]
    (join : A → S → S) (J : S → ι → ℝ) (B v : ι → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i, 0 ≤ B i)
    (hcover : ∀ i, ρ ≤ 1-v i) (hunion : ∀ i, 1-v i ≤ 2*ρ)
    (hstep : ∀ f i, (∑ a, J (join a f) i) =
      (Fintype.card A : ℝ) * (B i + v i * J f i))
    (base : S) (hbase : ∀ i, J base i = 0) :
    ∃ ℓ : List A, ℓ.length = ⌈1/ρ⌉₊ ∧
      ((∑ i, B i) * ((1 - Real.exp (-1))/(2*ρ))) ≤
        ∑ i, J (ℓ.foldr join base) i := by
  let k := ⌈1/ρ⌉₊
  have hk : 1 ≤ (k : ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil (1/ρ))
  obtain ⟨l, hl, hval⟩ :=
    scExtractActual join J B v hv hstep base k (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨l, hl, ?_⟩
  simp only [one_mul, hbase, scIter_from_constant] at hval
  apply le_trans ?_ hval
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (scFiniteGain ρ (v i) k hρ (hv i) (hcover i) (hunion i) hk) (hB i)
```
