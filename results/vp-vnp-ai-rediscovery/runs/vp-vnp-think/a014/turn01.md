```lean
inductive GradientProductTower {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B : Submodule R A) : ℕ → Submodule R A → Prop where
  | base : GradientProductTower B 0 B
  | step {m : ℕ} {W : Submodule R A} {a b : A}
      (prev : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
      GradientProductTower B (m + 1) (W ⊔ Submodule.span R ({a * b} : Set A))

private theorem grad_adjoin {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {B W : Submodule R A} {m : ℕ} {a b : A}
    (h : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
    ∃ T : Submodule R A, GradientProductTower B (m + 1) T ∧ W ≤ T ∧ a * b ∈ T := by
  refine ⟨_, GradientProductTower.step h ha hb, le_sup_left, ?_⟩
  exact (show Submodule.span R ({a * b} : Set A) ≤
      W ⊔ Submodule.span R ({a * b} : Set A) from le_sup_right)
    (Submodule.subset_span (by simp))

private def GradRow {R A I : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (L : Submodule R A) (d : ℕ → I → A) (k : ℕ) : Prop :=
  (∀ v, d k v = 0 ∨ d k v = 1) ∨
    ∃ i < k, ∃ j < k, ∃ a ∈ L, ∃ b ∈ L,
      ∀ v, d k v = a * d i v + b * d j v

private theorem grad_pullback {R A I : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B L : Submodule R A) (d : ℕ → I → A) (s : ℕ) :
    (∀ k < s, GradRow L d k) →
    ∀ {m : ℕ} {W : Submodule R A}, GradientProductTower B m W → L ≤ W →
      ∀ w : ℕ → A, (∀ j < s, w j ∈ W) →
        ∃ q ≤ m + 2 * s, ∃ T : Submodule R A, GradientProductTower B q T ∧ W ≤ T ∧
          ∀ v, (∑ j ∈ Finset.range s, w j * d j v) ∈ T := by
  classical
  induction s with
  | zero =>
    intro _ m W hW _ w _
    exact ⟨m, by omega, W, hW, le_rfl, fun _ => by simp⟩
  | succ k ih =>
    intro hg m W hW hLW w hw
    have hg' : ∀ j < k, GradRow L d j := fun j hj => hg j (by omega)
    have hwk := hw k (Nat.lt_succ_self k)
    rcases hg k (Nat.lt_succ_self k) with lit | ⟨i, hi, j, hj, a, ha, b, hb, hd⟩
    · obtain ⟨q, hq, T, hT, hWT, hsum⟩ :=
        ih hg' hW hLW w (fun j hj => hw j (by omega))
      refine ⟨q, by omega, T, hT, hWT, ?_⟩
      intro v
      rw [Finset.sum_range_succ]
      apply T.add_mem (hsum v)
      rcases lit v with hv | hv
      · simp [hv]
      · simpa only [hv, mul_one] using hWT hwk
    · obtain ⟨W₁, h₁, hW₁, hwa⟩ := grad_adjoin hW hwk (hLW ha)
      obtain ⟨W₂, h₂, h₁₂, hwb⟩ := grad_adjoin h₁ (hW₁ hwk) (hW₁ (hLW hb))
      let bump (u : ℕ → A) (t : ℕ) (c : A) (z : ℕ) :=
        u z + if z = t then c else 0
      have bump_sum (u : ℕ → A) (t : ℕ) (ht : t < k) (c : A) (v : I) :
          (∑ z ∈ Finset.range k, bump u t c z * d z v) =
            (∑ z ∈ Finset.range k, u z * d z v) + c * d t v := by
        simp [bump, add_mul, Finset.sum_add_distrib, ite_mul, ht]
      have bump_mem (u : ℕ → A) (hu : ∀ z < k, u z ∈ W₂)
          (t : ℕ) (c : A) (hc : c ∈ W₂) : ∀ z < k, bump u t c z ∈ W₂ := by
        intro z hz
        change u z + (if z = t then c else 0) ∈ W₂
        apply W₂.add_mem (hu z hz)
        split
        · exact hc
        · exact W₂.zero_mem
      let w' := bump (bump w i (w k * a)) j (w k * b)
      have hw' : ∀ z < k, w' z ∈ W₂ :=
        bump_mem _ (bump_mem w (fun z hz => h₁₂ (hW₁ (hw z (by omega))))
          i _ (h₁₂ hwa)) j _ hwb
      obtain ⟨q, hq, T, hT, h₂T, hsum⟩ :=
        ih hg' h₂ ((hLW.trans hW₁).trans h₁₂) w' hw'
      refine ⟨q, by omega, T, hT, (hW₁.trans h₁₂).trans h₂T, ?_⟩
      intro v
      have heq : (∑ z ∈ Finset.range (k + 1), w z * d z v) =
          ∑ z ∈ Finset.range k, w' z * d z v := by
        change _ = ∑ z ∈ Finset.range k,
          bump (bump w i (w k * a)) j (w k * b) z * d z v
        rw [Finset.sum_range_succ, bump_sum _ j hj _ v, bump_sum w i hi _ v, hd v]
        ring
      rw [heq]
      exact hsum v

/-- All specialized partial derivatives of an `s`-gate output belong to a
single tower of at most `3*s` products of available linear combinations.
The specialization is applied after differentiation, so it may set the
differentiated variables to zero. -/
theorem computes_specialized_gradient_tower {R V A : Type} [CommRing R] [CommRing A]
    [Algebra R A] [DecidableEq V] (φ : MvPolynomial V R →ₐ[R] A)
    (B : Submodule R A) (hX : ∀ v : V, φ (X v) ∈ B) (hC : ∀ c : R, φ (C c) ∈ B)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    ∃ q ≤ 3 * s, ∃ T : Submodule R A, GradientProductTower B q T ∧
      φ p ∈ T ∧ ∀ v, φ (MvPolynomial.pderiv v p) ∈ T := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  have pref : ∀ k : ℕ, k ≤ s →
      ∃ m ≤ k, ∃ W : Submodule R A, GradientProductTower B m W ∧ B ≤ W ∧
        ∀ j < k, φ (l j) ∈ W := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, le_rfl, B, .base, le_rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ k ih =>
      intro hks
      obtain ⟨m, hm, W, hW, hBW, hval⟩ := ih (by omega)
      have finish {n : ℕ} {T : Submodule R A} (hn : n ≤ k + 1)
          (hT : GradientProductTower B n T) (hWT : W ≤ T) (hlast : φ (l k) ∈ T) :
          ∃ m ≤ k + 1, ∃ W : Submodule R A, GradientProductTower B m W ∧ B ≤ W ∧
            ∀ j < k + 1, φ (l j) ∈ W := by
        refine ⟨n, hn, T, hT, hBW.trans hWT, ?_⟩
        intro j hj
        by_cases e : j = k
        · simpa only [e] using hlast
        · exact hWT (hval j (by omega))
      rcases hl k (by omega) with
        ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [hx] using hBW (hX x)
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [hc] using hBW (hC c)
      · apply finish (by omega : m ≤ k + 1) hW le_rfl
        simpa only [he, map_add] using W.add_mem (hval i hi) (hval j hj)
      · obtain ⟨T, hT, hWT, hab⟩ := grad_adjoin hW (hval i hi) (hval j hj)
        apply finish (by omega : m + 1 ≤ k + 1) hT hWT
        simpa only [he, map_mul] using hab
  obtain ⟨m, hm, W, hW, hBW, hval⟩ := pref s le_rfl
  have hone : (1 : A) ∈ W := hBW (by simpa using hC 1)
  let d (k : ℕ) (v : V) := φ (MvPolynomial.pderiv v (l k))
  have rows : ∀ k < s, GradRow W d k := by
    intro k hk
    rcases hl k hk with
      ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · left
      intro v
      by_cases e : v = x
      · subst x
        right
        first
        | simp [d, hx] <;> done
        | simp [d, hx, MvPolynomial.pderiv_X, Pi.single_apply]
      · left
        first
        | simp [d, hx, e, Ne.symm e] <;> done
        | simp [d, hx, MvPolynomial.pderiv_X, Pi.single_apply, e, Ne.symm e]
    · left
      intro v
      exact Or.inl (by simp [d, hc])
    · right
      refine ⟨i, hi, j, hj, 1, hone, 1, hone, ?_⟩
      intro v
      simp [d, he]
    · right
      refine ⟨i, hi, j, hj, φ (l j), hval j (lt_trans hj hk),
        φ (l i), hval i (lt_trans hi hk), ?_⟩
      intro v
      dsimp only [d]
      rw [he]
      first
      | rw [Derivation.leibniz] <;> simp only [smul_eq_mul, map_mul, map_add] <;> ring
      | simp only [MvPolynomial.pderiv_mul, map_add, map_mul] <;> ring
  let w (j : ℕ) : A := if j = o then 1 else 0
  have hw : ∀ j < s, w j ∈ W := by
    intro j _
    by_cases e : j = o
    · simpa [w, e] using hone
    · simp [w, e]
  obtain ⟨q, hq, T, hT, hWT, hsum⟩ :=
    grad_pullback B W d s rows hW le_rfl w hw
  refine ⟨q, by omega, T, hT, ?_, ?_⟩
  · simpa only [hout] using hWT (hval o ho)
  · intro v
    simpa [w, d, ite_mul, ho, hout] using hsum v
```
