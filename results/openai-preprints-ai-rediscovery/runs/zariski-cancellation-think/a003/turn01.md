```lean
open MvPolynomial

private theorem ru_expand {m : ℕ} (g : (Fin m → ℂ) →ₗ[ℂ] ℂ) (x : Fin m → ℂ) :
    (∑ j, g (Pi.single j 1) * x j) = g x := by
  classical
  calc
    _ = ∑ j, g (Pi.single j (x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (Pi.single j (x j) : Fin m → ℂ) = x j • Pi.single j 1 := by
        ext k
        by_cases hk : k = j
        · subst k; simp
        · simp [hk]
      rw [he, map_smul, smul_eq_mul, mul_comm]
    _ = g x := by rw [← map_sum, Finset.univ_sum_single]

private theorem ru_affine_coeff {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hp : ∀ x, eval x p = eval 0 p + L x) (i : Fin m) :
    eval 0 (pderiv i p) = L (Pi.single i 1) := by
  classical
  have he : p = C (eval 0 p) + ∑ j, C (L (Pi.single j 1)) * X j := by
    apply MvPolynomial.funext
    intro x
    rw [hp x]
    simp only [map_add, map_sum, map_mul, eval_C, eval_X, ru_expand]
  rw [he]
  simp [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_ite, ite_mul]

private theorem ru_mixed {m : ℕ} (i j : Fin m) (q : MvPolynomial (Fin m) ℂ) :
    pderiv i (pderiv j q) = pderiv j (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, eq_comm] <;> ring

private theorem ru_eval {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (f : Polynomial ℂ) :
    eval x (Polynomial.aeval (X i : MvPolynomial (Fin m) ℂ) f) = f.eval (x i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem ru_diff {m : ℕ} (i j : Fin m) (f : Polynomial ℂ) :
    pderiv j (Polynomial.aeval (X i : MvPolynomial (Fin m) ℂ) f) =
      pderiv j (X i) * Polynomial.aeval (X i) f.derivative := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.derivative_add, hp, hq, mul_add]
  | monomial k a =>
    induction k with
    | zero => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    | succ k ih =>
      have he : Polynomial.monomial (k + 1) a = Polynomial.monomial k a * Polynomial.X := by
        simp [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]
      rw [he]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, map_mul, map_add,
        map_one, Polynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih]
      ring

private theorem ru_line_dichotomy (f : Polynomial ℂ) :
    (∃ a b : ℂ, ∀ z : ℂ, f.eval z = a + b * z) ∨
    (∀ a b : ℂ, ∃ z : ℂ, f.eval z = a + b * z) := by
  classical
  by_cases H : ∃ a b : ℂ, ∀ z : ℂ, f.eval z = a + b * z
  · exact Or.inl H
  refine Or.inr fun a b => ?_
  let p := f - (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hd : p.natDegree ≠ 0 := by
    intro hd
    have he := Polynomial.eq_C_of_natDegree_eq_zero hd
    have he' (z : ℂ) : p.eval z = p.coeff 0 := by
      simpa only [Polynomial.eval_C] using congrArg (Polynomial.eval z) he
    apply H
    refine ⟨p.coeff 0 + a, b, fun z => ?_⟩
    calc
      f.eval z = p.eval z + (a + b * z) := by simp [p]
      _ = _ := by rw [he']; ring
  have hp : p ≠ 0 := by intro hp; simp [hp] at hd
  have hpos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨z, hz⟩ : ∃ z : ℂ, p.IsRoot z := by
    apply IsAlgClosed.exists_root <;>
      first | exact ne_of_gt hpos | exact hd | exact hpos | exact Nat.pos_of_ne_zero hd
  refine ⟨z, sub_eq_zero.mp ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

-- A nowhere-zero symmetric affine gradient with a univariate perturbation in
-- its own coordinate direction still lies in an affine hyperplane avoiding zero.
private theorem ru_separate {m : ℕ} (i : Fin m) (b : Fin m → ℂ)
    (M : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hM : ∀ j k, M (Pi.single j 1) k = M (Pi.single k 1) j)
    (h : Polynomial ℂ)
    (hn : ∀ x : Fin m → ℂ, b + M x + h.eval (x i) • Pi.single i 1 ≠ 0) :
    ∃ g : (Fin m → ℂ) →ₗ[ℂ] ℂ,
      ∀ x : Fin m → ℂ, g (b + M x + h.eval (x i) • Pi.single i 1) = 1 := by
  classical
  let V := Fin m → ℂ
  let c : V := Pi.single i 1
  change ∀ x : V, b + M x + h.eval (x i) • c ≠ 0 at hn
  change ∃ g : V →ₗ[ℂ] ℂ, ∀ x : V, g (b + M x + h.eval (x i) • c) = 1
  rcases ru_line_dichotomy h with ⟨a, d, had⟩ | hinter
  · let B := b + a • c
    let N : V →ₗ[ℂ] V := M + d • (LinearMap.proj i : V →ₗ[ℂ] ℂ).smulRight c
    have he (x : V) : b + M x + h.eval (x i) • c = B + N x := by
      simp [B, N, had, add_smul, mul_smul, add_assoc, add_left_comm, add_comm]
    have hb : B ∉ N.range := by
      rintro ⟨x, hx⟩
      exact hn (-x) (by rw [he, map_neg, hx, add_neg_cancel])
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hb
    refine ⟨(g B)⁻¹ • g, fun x => ?_⟩
    have hz : g (N x) = 0 := hk (LinearMap.mem_range_self N x)
    rw [he]
    simp [hz, hg, smul_eq_mul]
  · let U : Submodule ℂ V := M.range ⊔ Submodule.span ℂ {c}
    have hb : b ∉ U := by
      intro hb
      obtain ⟨y, ⟨v, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp hb
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have bad (x : V) (r : ℂ) (hm : M x = -M v + r • c)
          (hh : a + r + h.eval (x i) = 0) : False := by
        apply hn x
        calc
          _ = (a + r + h.eval (x i)) • c := by
            rw [← hyz, hm]
            simp only [add_smul]
            abel
          _ = 0 := by rw [hh, zero_smul]
      by_cases hc : c ∈ M.range
      · obtain ⟨u, hu⟩ := hc
        have line (t : ℂ) (ht : a + t + h.eval (-v i + t * u i) = 0) : False := by
          apply bad (-v + t • u) t
          · rw [map_add, map_neg, map_smul, hu]
          · exact ht
        by_cases hui : u i = 0
        · apply line (-(a + h.eval (-v i)))
          simp [hui] <;> ring
        obtain ⟨z, hz⟩ := hinter (-(v i / u i) - a) (-(u i)⁻¹)
        let t := (z + v i) / u i
        have ht : -v i + t * u i = z := by
          dsimp [t]
          field_simp [hui] <;> ring
        apply line t
        rw [ht, hz]
        dsimp [t]
        field_simp [hui] <;> ring
      · obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hc
        let u : V := fun j => g (Pi.single j 1)
        have hu : M u = 0 := by
          funext j
          calc
            M u j = ∑ k, M (Pi.single k 1) j * u k :=
              (ru_expand ((LinearMap.proj j : V →ₗ[ℂ] ℂ).comp M) u).symm
            _ = ∑ k, g (Pi.single k 1) * M (Pi.single j 1) k := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hM k j]
              exact mul_comm _ _
            _ = g (M (Pi.single j 1)) := ru_expand g _
            _ = 0 := hk (LinearMap.mem_range_self M _)
        have hui : u i ≠ 0 := hg
        obtain ⟨z, hz⟩ := hinter (-a) 0
        let t := (z + v i) / u i
        apply bad (-v + t • u) 0
        · simp [hu]
        · change a + 0 + h.eval (-v i + t * u i) = 0
          have ht : -v i + t * u i = z := by
            dsimp [t]
            field_simp [hui] <;> ring
          rw [ht, hz]
          ring
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hb
    have hm (x : V) : g (M x) = 0 :=
      hk ((show M.range ≤ U from le_sup_left) (LinearMap.mem_range_self M x))
    have hc : g c = 0 :=
      hk ((show Submodule.span ℂ {c} ≤ U from le_sup_right)
        (Submodule.subset_span (by simp : c ∈ ({c} : Set V))))
    refine ⟨(g b)⁻¹ • g, fun x => ?_⟩
    simp [hm, hc, hg, smul_eq_mul]

theorem cancellation_of_quadratic_plus_univariate_slice
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) (q : MvPolynomial (Fin (n + 1)) ℂ) (f : Polynomial ℂ)
    (hq : q.totalDegree ≤ 2)
    (hs : e Polynomial.X = q + Polynomial.aeval (X i) f) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let V := Fin (n + 1) → ℂ
  have hlin (j : Fin (n + 1)) := qc_affine (pderiv j q) (qc_pddeg q j (k := 1) hq)
  choose L hL using hlin
  let M := LinearMap.pi L
  let b : V := fun j => eval 0 (pderiv j q)
  let c : V := Pi.single i 1
  have hM (j k : Fin (n + 1)) : M (Pi.single j 1) k = M (Pi.single k 1) j := by
    change L k (Pi.single j 1) = L j (Pi.single k 1)
    rw [← ru_affine_coeff _ _ (hL k) j, ← ru_affine_coeff _ _ (hL j) k, ru_mixed j k]
  have hgrad (x : V) : (fun j => eval x (pderiv j (e Polynomial.X))) =
      b + M x + f.derivative.eval (x i) • c := by
    funext j
    change eval x (pderiv j (e Polynomial.X)) =
      b j + L j x + f.derivative.eval (x i) * c j
    rw [hs, map_add, map_add, hL j x, ru_diff, map_mul, ru_eval]
    by_cases hj : j = i
    · subst j; simp [b, c, pderiv_X]
    · simp [b, c, pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  obtain ⟨a, ha⟩ := qc_slice e
  have hn (x : V) : b + M x + f.derivative.eval (x i) • c ≠ 0 := by
    intro hz
    have hzero (j : Fin (n + 1)) : eval x (pderiv j (e Polynomial.X)) = 0 :=
      congrFun ((hgrad x).trans hz) j
    have hx := congrArg (eval x) ha
    simp [map_sum, hzero] at hx
  obtain ⟨g, hg⟩ := ru_separate i b M hM f.derivative hn
  have hv : (∑ j, C (g (Pi.single j 1)) * pderiv j (e Polynomial.X)) = 1 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_mul, eval_C, map_one]
    rw [ru_expand g (fun j => eval x (pderiv j (e Polynomial.X))), hgrad, hg]
  obtain ⟨E, hE⟩ := qc_rectify _ _ hv
  exact qc_descend (e.trans E) hE
```
