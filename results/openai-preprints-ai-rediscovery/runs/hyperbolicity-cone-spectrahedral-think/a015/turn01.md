```lean
private theorem marked_gap_constant_column {n : Type*} [Fintype n]
    (f : n → Polynomial ℝ) (j : n) (c : ℝ)
    (h : (∑ i, (f i) ^ 2) = Polynomial.C c * f j) :
    ∀ i, f i = Polynomial.C ((f i).coeff 0) := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset n)
    (fun i => (f i).natDegree) ⟨j, Finset.mem_univ j⟩
  let m := (f a).natDegree
  have hm (i : n) : (f i).natDegree ≤ m := ha i (Finset.mem_univ i)
  have hm0 : m = 0 := by
    by_contra hn
    have hs (i : n) : ((f i) ^ 2).coeff (m + m) = ((f i).coeff m) ^ 2 := by
      by_cases hz : f i = 0
      · simp [hz]
      have hd := Polynomial.natDegree_mul hz hz
      rcases lt_or_eq_of_le (hm i) with hi | hi
      · have ht : (f i * f i).natDegree < m + m := hd.trans_lt (add_lt_add hi hi)
        simp [pow_two, Polynomial.coeff_eq_zero_of_natDegree_lt ht,
          Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      · simp only [← hi, pow_two, ← hd]
        change (f i * f i).leadingCoeff = (f i).leadingCoeff * (f i).leadingCoeff
        simp
    have hj : (f j).coeff (m + m) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hm j; omega)
    have hsum : (∑ i, ((f i).coeff m) ^ 2) = 0 := by
      have he := congrArg (fun p : Polynomial ℝ => p.coeff (m + m)) h
      first
      | simpa only [Polynomial.finset_sum_coeff, hs, Polynomial.coeff_C_mul, hj, mul_zero]
          using he
      | simpa [hs, Polynomial.coeff_C_mul, hj] using he
    have hle : ((f a).coeff m) ^ 2 ≤ ∑ i, ((f i).coeff m) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ((f i).coeff m)) (Finset.mem_univ a)
    rw [hsum] at hle
    have hz : (f a).coeff m = 0 := by
      simpa using le_antisymm hle (sq_nonneg _)
    change (f a).leadingCoeff = 0 at hz
    have hf : f a = 0 := by simpa using hz
    exact hn (by simp [m, hf])
  intro i
  apply Polynomial.ext
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have ht : (f i).natDegree < k + 1 := by have := hm i; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt ht, Polynomial.coeff_C]

private theorem marked_gap_frame {n : Type*} [Fintype n]
    (c : ℝ) (roots : List ℝ) (B : n → n → Polynomial ℝ)
    (h : ∀ j, (∑ i, (B i j) ^ 2) =
      Polynomial.C c * (roots.map (fun r => Polynomial.X - Polynomial.C r)).prod * B j j) :
    ∃ V : n → n → ℝ, ∀ i j, B i j =
      (roots.map (fun r => Polynomial.X - Polynomial.C r)).prod * Polynomial.C (V i j) := by
  classical
  induction roots generalizing B with
  | nil =>
    refine ⟨fun i j => (B i j).coeff 0, ?_⟩
    intro i j
    simpa using marked_gap_constant_column (fun k => B k j) j c (by simpa using h j) i
  | cons r roots ih =>
    let q : Polynomial ℝ := Polynomial.X - Polynomial.C r
    let d : Polynomial ℝ := (roots.map (fun s => Polynomial.X - Polynomial.C s)).prod
    have hf (j : n) : (∑ i, (B i j) ^ 2) = Polynomial.C c * (q * d) * B j j := by
      simpa only [List.map_cons, List.prod_cons, q, d] using h j
    have hz (i j : n) : q ∣ B i j := by
      apply Polynomial.dvd_iff_isRoot.mpr
      let ev : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom r
      change ev (B i j) = 0
      have hev : ev q = 0 := by
        change Polynomial.eval r (Polynomial.X - Polynomial.C r) = 0
        simp
      have hh := congrArg ev (hf j)
      simp only [map_sum, map_pow, map_mul, hev, zero_mul, mul_zero] at hh
      have hle : (ev (B i j)) ^ 2 ≤ ∑ k, (ev (B k j)) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (ev (B k j))) (Finset.mem_univ i)
      rw [hh] at hle
      simpa using le_antisymm hle (sq_nonneg _)
    choose G hG using hz
    have hn : q ≠ 0 := by
      intro he
      have hh := congrArg (fun p : Polynomial ℝ => p.coeff 1) he
      simpa [q, Polynomial.coeff_sub, Polynomial.coeff_C] using hh
    have hsmall (j : n) : (∑ i, (G i j) ^ 2) = Polynomial.C c * d * G j j := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      calc
        q ^ 2 * (∑ i, (G i j) ^ 2) = ∑ i, (B i j) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hG i j, mul_pow]
        _ = Polynomial.C c * (q * d) * B j j := hf j
        _ = q ^ 2 * (Polynomial.C c * d * G j j) := by rw [hG j j]; ring
    obtain ⟨V, hV⟩ := ih G hsmall
    refine ⟨V, ?_⟩
    intro i j
    have hv : G i j = d * Polynomial.C (V i j) := hV i j
    simpa only [List.map_cons, List.prod_cons, q, d, mul_assoc] using
      (calc B i j = q * G i j := hG i j
            _ = q * (d * Polynomial.C (V i j)) := by rw [hv])

/-- An obstruction to a moving marked eigenspace, with no bound on its rank.
For a rational eigenbranch, clear denominators in the eigenvalue equation to
get `A`. A complementary spectral polynomial gives `S`: it kills the other
branches, and modulo `A` it is the scalar branch gap `D`. If that gap splits
over the reals, the branch has a single nonzero real eigenvector valid
identically in the line parameter, not just an eigenvector at each point. -/
theorem marked_split_gap_common_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (A S T : Matrix n n (Polynomial ℝ)) (D : Polynomial ℝ)
    (hS : S ≠ 0) (hsym : S.IsSymm) (hAS : A * S = 0)
    (hsep : S = D • (1 : Matrix n n (Polynomial ℝ)) + T * A)
    (hsplit : ∃ c : ℝ, ∃ roots : List ℝ,
      D = Polynomial.C c * (roots.map (fun r => Polynomial.X - Polynomial.C r)).prod) :
    ∃ v : n → ℝ, v ≠ 0 ∧ ∀ i, (∑ k, A i k * Polynomial.C (v k)) = 0 := by
  classical
  have hSS : S * S = D • S := calc
    S * S = (D • (1 : Matrix n n (Polynomial ℝ)) + T * A) * S :=
      congrArg (fun M => M * S) hsep
    _ = D • S := by simp [add_mul, smul_mul_assoc, mul_assoc, hAS]
  have hcol (j : n) : (∑ k, (S k j) ^ 2) = D * S j j := by
    have hh := congrArg (fun M : Matrix n n (Polynomial ℝ) => M j j) hSS
    change (∑ k, S j k * S k j) = D * S j j at hh
    calc
      (∑ k, (S k j) ^ 2) = ∑ k, S j k * S k j := by
        apply Finset.sum_congr rfl
        intro k _
        have hk := congrFun (congrFun hsym j) k
        change S k j = S j k at hk
        rw [← hk, pow_two]
      _ = D * S j j := hh
  obtain ⟨c, roots, hr⟩ := hsplit
  obtain ⟨V, hV⟩ := marked_gap_frame c roots S (by simpa only [hr] using hcol)
  let d : Polynomial ℝ := (roots.map (fun r => Polynomial.X - Polynomial.C r)).prod
  have hv (i j : n) : S i j = d * Polynomial.C (V i j) := hV i j
  obtain ⟨a, j, haj⟩ : ∃ a j, S a j ≠ 0 := by
    by_contra! hall
    apply hS
    apply Matrix.ext
    intro i j
    exact hall i j
  have hd : d ≠ 0 := fun he => haj (by rw [hv a j, he, zero_mul])
  refine ⟨fun k => V k j, ?_, ?_⟩
  · intro he
    have hz : V a j = 0 := congrFun he a
    exact haj (by rw [hv a j, hz, Polynomial.C_0, mul_zero])
  · intro i
    apply mul_left_cancel₀ hd
    rw [mul_zero, Finset.mul_sum]
    calc
      (∑ k, d * (A i k * Polynomial.C (V k j))) = (A * S) i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [hv k j]
        ring
      _ = 0 := by rw [hAS]; rfl
```
