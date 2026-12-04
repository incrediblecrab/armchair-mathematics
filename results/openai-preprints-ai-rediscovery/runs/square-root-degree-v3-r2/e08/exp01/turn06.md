REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The Lean proof establishes the affine-cover variance inequality, the dual-word lemma for an individual cell, and the resulting \(C=1\) bound conditional on a cover with dual weights at most \(\deg f\). The exact computations support the **average-deficit** approach. In contrast, requiring a dual-weight cap on **every** cell fails, even if the cap is \(K\deg f\) for an arbitrary fixed \(K\).

**Verified reduction.** Write \(L=\sum_i X_i\), and let \(m_B=\mathbb E_B L\) for a cell in a monochromatic exact cover with cell probabilities \(p_B\). Exact coverage gives \(\sum_B p_Bm_B=0\) and \(\sum_Bp_B\mathbb E_B L^2=n\). Consequently,
\[
D:=\sum_Bp_B(n-\operatorname{Var}_B L)=\sum_Bp_Bm_B^2.
\]
If \(g_B\) is the cell’s color, then \(\operatorname{singletonSum}(f)=\sum_Bp_B(g_B-\mathbb Ef)m_B\). Weighted Cauchy–Schwarz gives
\[
\operatorname{singletonSum}(f)^2\le (1-(\mathbb Ef)^2)D.
\]

For the cell lemma, parameterize its coordinates as \(X_i=o_i\chi_{t_i}\), with \(o_i\in\{-1,1\}\). Choose a largest set \(S\) for which \(\prod_{i\in S}\chi_{t_i}=1\) and \(\sum_{i\in S}X_i\) is constant. Every fixed coordinate belongs to \(S\), since otherwise it could be added. Two remaining coordinates with the same character cannot have opposite signs, since then both could be added. Thus outside \(S\) each coordinate has variance one and every pair has nonnegative covariance, by character orthogonality. This gives \(\operatorname{Var}_B L\ge n-|S|\), and \(S\) is a dual word.

**Exact cover optima.** The LP minimized \(2^{-n}\sum_B w_B|B|m_B^2\) over all monochromatic affine cells, with \(w_B\ge0\) and \(\sum_{B\ni x}w_B=1\). Every reported optimum was checked with rational primal and dual solutions of equal value; these computations were not formalized in Lean.

| Tables tested | Number | Maximum minimum deficit |
|---|---:|---:|
| Aligned four-bit tables, degree 0 | 1 orbit | \(0\) |
| Aligned four-bit tables, degree 1 | 1 orbit | \(1\) |
| Aligned four-bit tables, degree 2 | 6 orbits | \(3/2\) |
| Aligned four-bit tables, degree 3 | 98 orbits | \(5/2\) |
| Selected aligned six-bit odd tables of degree at most 3 | 170 tables | \(11/4\) |

The four-bit run was exhaustive over all 2,884 aligned degree-deficient tables, using coordinate permutations and simultaneous input/output negation. The six-bit run was a sample, not a classification.

**An explicit optimal cover.** For the six-bit cubic with negative-set mask `0x7ff8eca8eac8e001`, the negative class \(I\) consists of \(0\), ten weight-three points, all fifteen weight-four points, and all six weight-five points. The other class is its antipodal image. The optimum \(11/4\) has a short certificate independent of the LP solver:

1. Partition the six coordinates into three pairs. The zero vector and the complements of the three pairs form an affine plane in \(I\): the XOR of any two nonzero members is the third. Its mean \(m_B\) is zero.
2. Pair the six weight-five points with six distinct weight-three points; these lines have mean \(-2\). Pair the four remaining weight-three points with four unused weight-four points; these lines have mean \(-1\). Leave the eight remaining weight-four points as singletons of mean \(-2\). The cost numerator on \(I\) is \(12\cdot4+8\cdot1+8\cdot4=88\). Reflect the partition for the other color. Thus \(D=88/32=11/4\).
3. For the matching lower bound, assign \(y_x=-3L(x)-2+8\mathbf1_{\{x=0\}}\) on \(I\). Each affine cell has integral mean \(m\), since only fixed coordinates contribute. Hence \((m+1)(m+2)\ge0\). For a cell containing \(0\), all fixed coordinates are positive, so \(m\ge0\). If its size is at least four then \(|B|(m+1)(m+2)\ge8\). If its size is two, its other point is not the all-ones bit vector, so at least one coordinate is fixed and \(m\ge1\). For the singleton at zero, \(m=6\). These cases give \(\sum_{x\in B}y_x\le |B|m^2\) for every cell in \(I\). Since \(\sum_{x\in I}L(x)=-48\), the dual value is \(144-64+8=88\).

**Why the pointwise cap fails.** This same cubic is fully sensitive at \(0\): all six neighbors have the other color. Oddness makes it fully sensitive at the antipode as well. Its \(r\)-fold disjoint block iterate has \(N=6^r\) inputs and degree at most \(3^r\) by polynomial substitution. It is fully sensitive at zero: flipping one leaf flips the output of each gate on its path to the root, since the unperturbed input to each such gate is a uniform corner.

A monochromatic affine cell through that point has direction space \(W\) containing no coordinate vector \(e_i\). For each \(i\), some word in \(W^\perp\) must therefore have bit \(i\) set, since \((W^\perp)^\perp=W\). A uniform word of \(W^\perp\) has each bit set with probability \(1/2\), hence mean weight \(N/2\). The zero word has positive probability, so **some dual word has weight strictly greater than \(N/2\)**. Any exact cover needs a cell through this point. Its maximum dual weight divided by the degree is therefore greater than \(6^r/(2\cdot3^r)=2^{r-1}\).

This rules out a universal pointwise dual-weight cap, **not** a cheap exact cover or \(P\). The missing step is to bound the *average* deficit by \(O(\deg f)\) in arbitrary dimension.

**Compiled Lean text.** The following is the dependency-complete Turn 5 addition against the supplied library; it compiled with no `sorry`.

```lean
private noncomputable def acL (n : ℕ) (x : Cube (Fin n)) : ℝ :=
  ∑ i : Fin n, character {i} x

private theorem acL_moments (n : ℕ) :
    average (acL n) = 0 ∧ average (fun x => (acL n x)^2) = (n : ℝ) := by
  classical
  have hz (i : Fin n) : average (character ({i} : Finset (Fin n))) = 0 := by
    change average (fun x : Cube (Fin n) => character {i} x) = 0
    simpa [character] using (cut_orth ({i} : Finset (Fin n)) ∅)
  constructor
  · unfold acL
    rw [cut_avg_sum]
    simp [hz]
  · have he (x : Cube (Fin n)) : (acL n x)^2 =
        ∑ i : Fin n, ∑ j : Fin n, character {i} x * character {j} x := by
      change (∑ i : Fin n, character {i} x)^2 = _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [he]
    simp [cut_avg_sum, cut_orth]

private theorem ac_disintegrate {κ α : Type*} [Fintype κ] [Fintype α]
    (p : κ → ℝ) (q : κ → α → ℝ)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card α : ℝ)⁻¹) (h : α → ℝ) :
    (∑ b, p b * ∑ x, q b x * h x) = average h := by
  calc
    _ = ∑ b, ∑ x, (p b * q b x) * h x := by simp [Finset.mul_sum, mul_assoc]
    _ = ∑ x, ∑ b, (p b * q b x) * h x := Finset.sum_comm
    _ = average h := by simp only [← Finset.sum_mul, hc, average, Finset.mul_sum]

private theorem ac_weighted_cs {κ : Type*} [Fintype κ]
    (p u v : κ → ℝ) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, p b * (u b * v b))^2 ≤
      (∑ b, p b * (u b)^2) * (∑ b, p b * (v b)^2) := by
  have H (i j : κ) : 0 ≤ (p i * (u i)^2) * (p j * (v j)^2) +
      (p i * (v i)^2) * (p j * (u j)^2) -
      2 * ((p i * (u i * v i)) * (p j * (u j * v j))) := by
    nlinarith only [mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg (u i * v j - v i * u j))]
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => H i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hh
  nlinarith only [hh]

theorem affine_cover_variance_bound {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (g p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ)
    (hg : IsBoolean g) (hp : ∀ b, 0 ≤ p b)
    (hq : ∀ b, ∑ x, q b x = 1)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹)
    (hm : ∀ b x, q b x ≠ 0 → f x = g b) :
    let m := fun b => ∑ x, q b x * acL n x
    let V := fun b => (∑ x, q b x * (acL n x)^2) - (m b)^2
    let D := ∑ b, p b * ((n : ℝ) - V b)
    D = ∑ b, p b * (m b)^2 ∧
      (singletonSum f)^2 ≤ (1 - (average f)^2) * D := by
  classical
  let m := fun b => ∑ x, q b x * acL n x
  let u := average f
  have hone : average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 := by simp [average]
  have hmass : ∑ b, p b = 1 := by
    simpa only [mul_one, hq, hone] using
      ac_disintegrate p q hc (fun _ => (1 : ℝ))
  have trans (h : Cube (Fin n) → ℝ) :
      (∑ b, p b * (g b * ∑ x, q b x * h x)) = average (fun x => f x * h x) := by
    rw [← ac_disintegrate p q hc]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (p b * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q b x = 0
    · simp [hx]
    · rw [hm b x hx]
      ring
  have hgu : ∑ b, p b * g b = u := by
    simpa only [mul_one, hq, u] using trans (fun _ => 1)
  have hLA : singletonSum f = average (fun x => f x * acL n x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      acL, Finset.mul_sum, cut_avg_sum]
  have hcross : ∑ b, p b * (g b * m b) = singletonSum f := (trans (acL n)).trans hLA.symm
  have hzero : (∑ b, p b * m b) = 0 :=
    (ac_disintegrate p q hc (acL n)).trans (acL_moments n).1
  have hsecond := (ac_disintegrate p q hc (fun x => (acL n x)^2)).trans (acL_moments n).2
  have hvar : (∑ b, p b * (g b - u)^2) = 1 - u^2 := by
    have pt (b : κ) : p b * (g b-u)^2 =
        p b - (2*u)*(p b*g b) + u^2*p b := by
      rcases hg b with h | h <;> rw [h] <;> ring
    simp_rw [pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hgu]
    ring
  have hcov : (∑ b, p b * ((g b-u)*m b)) = singletonSum f := by
    have pt (b : κ) : p b * ((g b-u)*m b) = p b * (g b*m b) - u*(p b*m b) := by ring
    simp_rw [pt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, hcross]
    ring
  have hD : (∑ b, p b * ((n : ℝ) - ((∑ x, q b x * (acL n x)^2) - (m b)^2))) =
      ∑ b, p b * (m b)^2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, hsecond]
    ring
  refine ⟨hD, ?_⟩
  rw [hD]
  simpa only [hcov, hvar, u] using ac_weighted_cs p (fun b => g b-u) m hp

theorem affine_cell_dual_word {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (o : ι → Bool) (t : ι → Finset σ) :
    let L := fun y : Cube σ => ∑ i, sign (o i) * character (t i) y
    ∃ S : Finset ι, (∀ y : Cube σ, ∏ i ∈ S, character (t i) y = 1) ∧
      (Fintype.card ι : ℝ) - average (fun y => (L y - average L)^2) ≤ S.card := by
  classical
  let X (i : ι) (y : Cube σ) := sign (o i) * character (t i) y
  let L (y : Cube σ) := ∑ i, X i y
  let Good (s : Finset ι) : Prop :=
    (∀ y : Cube σ, ∏ i ∈ s, character (t i) y = 1) ∧
    ∃ c : ℝ, ∀ y : Cube σ, ∑ i ∈ s, X i y = c
  let V := Finset.univ.filter Good
  have hmem {s : Finset ι} : s ∈ V ↔ Good s := by simp [V]
  have hemp : (∅ : Finset ι) ∈ V := hmem.mpr ⟨by simp, 0, by simp⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image V Finset.card ⟨_,hemp⟩
  obtain ⟨hd,c,hsum⟩ := hmem.mp hS
  let R := Sᶜ
  have hfix {i : ι} (hi : i ∈ R) : t i ≠ ∅ := by
    intro he
    have hn : i ∉ S := by simpa [R] using hi
    have hG : Good (insert i S) := by
      refine ⟨?_, sign (o i) + c, ?_⟩
      · intro y
        rw [Finset.prod_insert hn, hd y, he] <;> simp [character]
      · intro y
        rw [Finset.sum_insert hn, hsum y] <;> simp [X, he, character]
    have h := hmax _ (hmem.mpr hG)
    rw [Finset.card_insert_of_notMem hn] at h
    omega
  have hsame {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (ht : t i = t j) : o i = o j := by
    by_contra hn
    have hij : i ≠ j := fun e => hn (congrArg o e)
    have hjS : j ∉ S := by simpa [R] using hj
    have hiS : i ∉ S := by simpa [R] using hi
    have hi' : i ∉ insert j S := by simp [hij,hiS]
    have ho : sign (o i) = -sign (o j) := by
      cases a : o i <;> cases b : o j <;> simp_all [sign]
    have hG : Good (insert i (insert j S)) := by
      refine ⟨?_, c, ?_⟩
      · intro y
        simp only [Finset.prod_insert hi', Finset.prod_insert hjS, hd y, ht, mul_one,
          cut_char_self]
      · intro y
        simp only [Finset.sum_insert hi', Finset.sum_insert hjS, hsum y, X, ht, ho]
        ring
    have h := hmax _ (hmem.mpr hG)
    rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjS] at h
    omega
  have hL (y : Cube σ) : L y = c + ∑ i ∈ R, X i y := by
    rw [← hsum y]
    exact (Finset.sum_add_sum_compl S (fun i => X i y)).symm
  have hz (i : ι) (hi : i ∈ R) : average (X i) = 0 := by
    have he : average (fun y : Cube σ => character (t i) y) = 0 := by
      simpa only [character, Finset.prod_empty, mul_one, if_neg (hfix hi)] using
        cut_orth (t i) (∅ : Finset σ)
    change average (fun y => sign (o i) * character (t i) y) = 0
    rw [cut_avg_scale, he, mul_zero]
  have hmean : average L = c := by
    have hr : average (fun y => ∑ i ∈ R, X i y) = 0 := by
      rw [cut_avg_sum]
      exact Finset.sum_eq_zero hz
    have hc : (Fintype.card (Cube σ) : ℝ) ≠ 0 := by positivity
    calc
      _ = average (fun y => c + ∑ i ∈ R, X i y) := congrArg average (funext hL)
      _ = average (fun _ : Cube σ => c) + average (fun y => ∑ i ∈ R, X i y) := by
        simp only [average, Finset.sum_add_distrib, mul_add]
      _ = c := by
        rw [hr, add_zero]
        simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hcross {i j : ι} (hi : i ∈ R) (hj : j ∈ R) :
      average (fun y => X i y * X j y) = if t i = t j then 1 else 0 := by
    have pt (y : Cube σ) : X i y * X j y =
        (sign (o i) * sign (o j)) * (character (t i) y * character (t j) y) := by
      dsimp only [X]; ring
    simp_rw [pt]
    rw [cut_avg_scale,cut_orth]
    by_cases e : t i = t j
    · simp [e,hsame hi hj e,pack_sign_sq]
    · simp [e]
  have he (y : Cube σ) : (∑ i ∈ R, X i y)^2 = ∑ i ∈ R, ∑ j ∈ R, X i y * X j y := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hge : (R.card : ℝ) ≤ average (fun y => (∑ i ∈ R, X i y)^2) := by
    simp_rw [he]
    rw [cut_avg_sum]
    calc
      (R.card : ℝ) = ∑ _i ∈ R, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [cut_avg_sum]
        calc
          (1 : ℝ) = ∑ j ∈ R, (if i = j then (1 : ℝ) else 0) := by simp [hi]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j hj
            rw [hcross hi hj]
            by_cases h : i = j
            · subst j; simp
            · by_cases eq : t i = t j <;> simp [h,eq]
  have hV : average (fun y => (L y - average L)^2) =
      average (fun y => (∑ i ∈ R, X i y)^2) := by
    rw [hmean]
    simp_rw [hL]
    simp
  have hcard : (S.card : ℝ) + (R.card : ℝ) = Fintype.card ι := by
    simpa [R] using Finset.sum_add_sum_compl S (fun _ => (1 : ℝ))
  refine ⟨S,hd,?_⟩
  change (Fintype.card ι : ℝ) - average (fun y => (L y - average L)^2) ≤ S.card
  rw [hV]
  linarith only [hcard,hge]

private theorem ac_var_raw {α : Type*} [Fintype α] [Nonempty α] (a : α → ℝ) :
    average (fun y => (a y - average a)^2) =
      average (fun y => (a y)^2) - (average a)^2 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have expand (c : ℝ) : average (fun y => (a y - c)^2) =
      average (fun y => (a y)^2) - (2*c)*average a + c^2 := by
    have pt (y : α) : (a y - c)^2 = (a y)^2 - (2*c)*a y + c^2 := by ring
    simp_rw [pt]
    simp only [average, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hc] <;> ring
  rw [expand]
  ring

theorem affine_cover_of_capped_duals {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ]
    (n d : ℕ) (f : Cube (Fin n) → ℝ) (g p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ)
    (o : κ → Fin n → Bool) (t : κ → Fin n → Finset σ)
    (hg : IsBoolean g) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, ∑ x, q b x = 1)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹)
    (hm : ∀ b x, q b x ≠ 0 → f x = g b)
    (hchart : ∀ b (h : ℝ → ℝ), (∑ x, q b x * h (acL n x)) =
      average (fun y : Cube σ => h (∑ i, sign (o b i) * character (t b i) y)))
    (hcap : ∀ b (S : Finset (Fin n)), (∀ y : Cube σ, ∏ i ∈ S, character (t b i) y = 1) →
      S.card ≤ d) : singletonSum f ≤ Real.sqrt (d : ℝ) := by
  classical
  let m (b : κ) := ∑ x, q b x * acL n x
  let V (b : κ) := (∑ x, q b x * (acL n x)^2) - (m b)^2
  let D := ∑ b, p b * ((n : ℝ) - V b)
  obtain ⟨hpos,hcov⟩ := affine_cover_variance_bound n f g p q hg hp hq hc hm
  change D = ∑ b, p b * (m b)^2 at hpos
  change (singletonSum f)^2 ≤ (1 - (average f)^2) * D at hcov
  have hD0 : 0 ≤ D := by
    rw [hpos]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (sq_nonneg _)
  have hlocal (b : κ) : (n : ℝ) - V b ≤ d := by
    let a (y : Cube σ) := ∑ i, sign (o b i) * character (t b i) y
    have e₁ : m b = average a := hchart b (fun z => z)
    have e₂ : (∑ x, q b x * (acL n x)^2) = average (fun y => (a y)^2) :=
      hchart b (fun z => z^2)
    obtain ⟨S,hword,hdef⟩ := affine_cell_dual_word (o b) (t b)
    have hb : (n : ℝ) - average (fun y => (a y - average a)^2) ≤ S.card := by
      simpa only [Fintype.card_fin] using hdef
    rw [ac_var_raw] at hb
    change (n : ℝ) - ((∑ x, q b x * (acL n x)^2) - (m b)^2) ≤ d
    rw [e₁,e₂]
    exact hb.trans (by exact_mod_cast hcap b S hword)
  have hone : average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 := by simp [average]
  have hmass : ∑ b, p b = 1 := by
    simpa only [mul_one, hq, hone] using ac_disintegrate p q hc (fun _ => (1 : ℝ))
  have hup : D ≤ (d : ℝ) := calc
    _ ≤ ∑ b, p b * (d : ℝ) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hlocal b) (hp b)
    _ = d := by rw [← Finset.sum_mul, hmass, one_mul]
  have hμ : 1 - (average f)^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hsq : (singletonSum f)^2 ≤ D := hcov.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ hD0)
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (hsq.trans hup)
```
