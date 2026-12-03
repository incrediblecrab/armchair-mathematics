REPORT:

Neither `answer_P` nor `answer_notP` was proved. The parallel-disk construction gives the proposed uniform Ahlfors-regular enlargement of every finite input. It also gives a correction to the proposed obstruction: **a single bi-Lipschitz embedding of a conull subset of the enlargement would suffice**, even if that subset omits the entire original zero section. Separate embeddings of pieces covering almost every point do not give the same conclusion.

Let \(S\) be finite, nonempty, and \(b\)-doubling. Rescale it to diameter at most \(1\), and choose \(q\ge1\) with \(2^q\ge2b\). Write \(r_n=4/2^n\). The checked net construction gives a birth index \(j(x)\) for each \(x\in S\): the anchors with \(j(x)\le n\) are \(r_n\)-separated, and every point of \(S\) is at distance strictly less than \(r_n\) from such an anchor. Put \(R_x=r_{j(x)}\) and form
\[
Y=\bigcup_{x\in S}\{x\}\times\overline B_{\mathbb R^q}(0,R_x)
   \ \subseteq\ \ell_2\oplus_2\mathbb R^q .
\]
This ambient space embeds isometrically into `RealL2` by using the first \(q\) coordinates for the vertical factor and shifting the original sequence by \(q\). Give \(Y\) the sum \(\mu\) of the fiber Lebesgue measures, normalized so a vertical disk of radius \(s\) has measure \(s^q\).

1. **Upper bound.** Take \(z=(x,v)\in Y\) and \(r=r_n\). Only anchors in \(B_S(x,r)\) can contribute to \(\mu(B_Y(z,r))\), and each contributes at most \(\min(r,R_y)^q\). There are at most \(b\) contributing anchors of radius at least \(r\): they are \(r\)-separated, so each open ball of radius \(r/2\) in a doubling cover contains at most one. For \(i\ge1\), contributing anchors of radius \(r/2^i\) are \(r/2^i\)-separated. Iterating the cover \(i+1\) times bounds their number by \(b^{i+1}\). Thus the upper bound is
   \[
   br^q+\sum_{i\ge1} b^{i+1}(r/2^i)^q
   \le br^q\left(1+\sum_{i\ge1}2^{-i}\right)=2br^q .
   \]
   For arbitrary \(0<r\le4\), round up to a dyadic radius less than \(2r\). For \(r>4\), the radius-\(4\) **anchor sum** already bounds the mass of all of \(Y\), since every horizontal distance is at most \(1\) and every \(R_y\le4\). Consequently \(\mu(B_Y(z,r))\le 2^{q+1}br^q\) at all radii.
2. **Lower bound and parallel disk.** For \(0<r\le16\), if \(R_x\ge r/8\), set \(w=(1-r/(8R_x))v\). Then \(\|w-v\|\le r/8\) and \(\|w\|\le R_x-r/8\). The closed vertical disk of radius \(r/8\) about \((x,w)\) is therefore in both \(Y\) and \(B_Y(z,r)\). Otherwise \(\|v\|<r/8\). Choose the first \(n\) with \(r_n\le r/4\); then \(r_n\ge r/8\). There is an anchor \(y\) within \(r/4\) of \(x\) with \(R_y\ge r_n\). Its vertical disk of radius \(r/8\) about zero lies in the ball: the sum of the horizontal and vertical displacements is less than \(r/4+r/8+r/8<r\). Hence \(\mu(B_Y(z,r))\ge(r/8)^q\). This covers every radius up to the diameter since \(\operatorname{diam}Y\le\sqrt{1+8^2}<16\).
3. **Restriction despite a null exceptional set.** Let \(G\subseteq Y\) be conull and take \(t=\min_{x\in S}R_x>0\). For each \(x\), the bad heights \(v\in B(0,t)\) for which \((x,v)\notin G\) have measure zero. Their **finite union** cannot exhaust \(B(0,t)\). At a height outside that union, \(x\mapsto(x,v)\) is an isometry of all of \(S\) into \(G\). Composing with an embedding of \(G\) preserves the dimension, lower scale, and distortion exactly. The checked lemma even allows positive total loss strictly smaller than the measure of \(B(0,t)\).

What remains missing is one map controlling distances **between** fibers with dimension and distortion uniform in \(b\). The distinction matters: vertical projection is an isometry on each individual disk but identifies every point of the zero section. Conversely, an embedding \(f\) of \(S\) with lower scale \(a\) and distortion \(D\) immediately embeds its enlargement by \((x,v)\mapsto(f(x),av)\) with the same constants, by adding \(a^2\|v-w\|^2\) to the squared-distance inequalities. Thus the construction is a quantitative reduction, not an embedding argument by itself. With the finite reduction in the research log, a uniform global or conull embedding theorem for these enlargements would settle the positive direction; the volume and disk estimates do not supply that theorem.

**Checked Lean text.** The following are the successful proof fragments from Turns 3–5, with duplicate declarations omitted. The concrete product-space and normalized-Lebesgue-measure interpretation above is mathematical; the checked measure lemma takes the closed-ball volume formula as a hypothesis.

```lean
noncomputable def parallelDisk_scale (n : ℕ) : ℝ := 4 / (2 : ℝ) ^ n

theorem parallelDisk_scale_pos (n : ℕ) : 0 < parallelDisk_scale n := by
  unfold parallelDisk_scale
  positivity

theorem parallelDisk_scale_add (n i : ℕ) :
    parallelDisk_scale (n + i) = parallelDisk_scale n / (2 : ℝ) ^ i := by
  simp only [parallelDisk_scale, pow_add, div_div]

theorem parallelDisk_scale_anti : Antitone parallelDisk_scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [parallelDisk_scale_add, pow_one]
  linarith [parallelDisk_scale_pos n]

theorem parallelDisk_extend {X : Type*} [MetricSpace X] (δ : ℝ) (hδ : 0 < δ)
    (A B : Finset X)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → δ ≤ dist u v) :
    ∃ C : Finset X, B ⊆ C ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → δ ≤ dist u v) ∧
      ∀ x ∈ A, ∃ y ∈ C, dist x y < δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨B, fun _ h => h, hB, by simp⟩
  | insert x A hx ih =>
    obtain ⟨C, hBC, hC, hcov⟩ := ih
    by_cases hnear : ∃ y ∈ C, dist x y < δ
    · refine ⟨C, hBC, hC, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hz'
      · exact hzx.symm ▸ hnear
      · exact hcov z hz'
    · have hgap (y : X) (hy : y ∈ C) : δ ≤ dist x y :=
        le_of_not_gt fun h => hnear ⟨y, hy, h⟩
      refine ⟨insert x C, fun z hz => Finset.mem_insert_of_mem (hBC hz), ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hux | hu'
        · rcases Finset.mem_insert.mp hv with hvx | hv'
          · exact (huv (hux.trans hvx.symm)).elim
          · rw [hux]
            exact hgap v hv'
        · rcases Finset.mem_insert.mp hv with hvx | hv'
          · rw [hvx, dist_comm]
            exact hgap u hu'
          · exact hC u hu' v hv' huv
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzx | hz'
        · exact ⟨x, Finset.mem_insert_self .., by simpa [hzx] using hδ⟩
        · obtain ⟨y, hy, hzy⟩ := hcov z hz'
          exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩

theorem parallelDisk_nets (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ net : ℕ → Finset X, Monotone net ∧
      (∀ n, ∀ u ∈ net n, ∀ v ∈ net n, u ≠ v → parallelDisk_scale n ≤ dist u v) ∧
      ∀ n (x : X), ∃ y ∈ net n, dist x y < parallelDisk_scale n := by
  classical
  let sep (n : ℕ) (C : Finset X) :=
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → parallelDisk_scale n ≤ dist u v
  let cov (n : ℕ) (C : Finset X) :=
    ∀ x : X, ∃ y ∈ C, dist x y < parallelDisk_scale n
  have step (n : ℕ) (B : Finset X) :
      ∃ C : Finset X, sep n C ∧ cov n C ∧ (sep n B → B ⊆ C) := by
    by_cases h : sep n B
    · obtain ⟨C, hBC, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ B h
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun _ => hBC⟩
    · obtain ⟨C, _, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ (∅ : Finset X) (by simp)
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun h' => (h h').elim⟩
  choose grow hs hc he using step
  let net (n : ℕ) : Finset X := Nat.rec (grow 0 ∅) (fun i B => grow (i+1) B) n
  have hn (n : ℕ) : sep n (net n) ∧ cov n (net n) := by
    cases n with
    | zero => exact ⟨hs 0 ∅, hc 0 ∅⟩
    | succ i => exact ⟨hs (i+1) (net i), hc (i+1) (net i)⟩
  refine ⟨net, ?_, fun n => (hn n).1, fun n => (hn n).2⟩
  apply monotone_nat_of_le_succ
  intro n
  apply he (n+1) (net n)
  intro u hu v hv huv
  exact (parallelDisk_scale_anti (Nat.le_succ n)).trans ((hn n).1 u hu v hv huv)

theorem parallelDisk_scale_small (d : ℝ) (hd : 0 < d) :
    ∃ n, parallelDisk_scale n ≤ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show 0 ≤ (k : ℝ) by positivity]
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2 ?_⟩
  have h := (div_lt_iff₀ hd).mp hn
  calc
    4 ≤ (n : ℝ) * d := h.le
    _ ≤ (2 : ℝ)^n * d := mul_le_mul_of_nonneg_right (by linarith [hp n]) hd.le
    _ = _ := mul_comm ..

theorem parallelDisk_birth (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ j : X → ℕ,
      (∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n) ∧
      ∀ n (x y : X), j x ≤ n → j y ≤ n → x ≠ y →
        parallelDisk_scale n ≤ dist x y := by
  classical
  obtain ⟨net, hmono, hsep, hcov⟩ := parallelDisk_nets X
  have exhaust (x : X) : ∃ n, x ∈ net n := by
    have isolate (A : Finset X) :
        ∃ d : ℝ, 0 < d ∧ ∀ y ∈ A, y ≠ x → d ≤ dist x y := by
      induction A using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | insert z A hz ih =>
        obtain ⟨d, hd, h⟩ := ih
        by_cases he : z = x
        · subst z
          exact ⟨d, hd, fun y hy hyx => h y ((Finset.mem_insert.mp hy).resolve_left hyx) hyx⟩
        · refine ⟨min d (dist x z), lt_min hd (dist_pos.mpr (Ne.symm he)), ?_⟩
          intro y hy hyx
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact min_le_right ..
          · exact (min_le_left ..).trans (h y hy hyx)
    obtain ⟨d, hd, hi⟩ := isolate Finset.univ
    obtain ⟨n, hn⟩ := parallelDisk_scale_small d hd
    obtain ⟨y, hy, hxy⟩ := hcov n x
    have he : y = x := by
      by_contra hne
      exact (not_lt_of_ge ((hi y (Finset.mem_univ _) hne).trans' hn)) hxy
    exact ⟨n, he ▸ hy⟩
  let j (x : X) := Nat.find (exhaust x)
  have hiff (x : X) (n : ℕ) : j x ≤ n ↔ x ∈ net n :=
    ⟨fun h => hmono h (Nat.find_spec (exhaust x)), fun h => Nat.find_min' (exhaust x) h⟩
  refine ⟨j, ?_, ?_⟩
  · intro n x
    obtain ⟨y, hy, hxy⟩ := hcov n x
    exact ⟨y, (hiff y n).2 hy, hxy⟩
  · intro n x y hx hy
    exact hsep n x ((hiff x n).1 hx) y ((hiff y n).1 hy)

theorem parallelDisk_pack {S : Set RealL2} {b : ℕ}
    (hd : DoublingAtMost S b) (δ : ℝ) (n : ℕ) :
    ∀ (r : ℝ), 0 < r → 2 * r ≤ (2 : ℝ) ^ n * δ →
    ∀ (x : S) (A : Finset S),
      (∀ u ∈ A, dist u x < r) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ ≤ dist u v) →
      A.card ≤ b ^ n := by
  classical
  induction n with
  | zero =>
    intro r hr hs x A hball hsep
    simp only [pow_zero, one_mul] at hs
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have ht := dist_triangle u x v
    rw [dist_comm x v] at ht
    linarith [hsep u hu v hv hne, hball u hu, hball v hv]
  | succ n ih =>
    intro r hr hs x A hball hsep
    obtain ⟨C, hcard, hcover⟩ := hd x r hr
    let F (c : S) := A.filter (fun u => dist u c < r / 2)
    have hsub : A ⊆ C.biUnion F := by
      intro u hu
      obtain ⟨c, hc, huc⟩ := hcover u (hball u hu)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hu, huc⟩⟩
    have hs' : 2 * (r / 2) ≤ (2 : ℝ) ^ n * δ := by
      rw [pow_succ] at hs
      nlinarith only [hs]
    have hF (c : S) : (F c).card ≤ b ^ n := by
      apply ih (r / 2) (by linarith) hs' c (F c)
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u hu v hv hne
        exact hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne
    calc
      A.card ≤ (C.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b ^ n := Finset.sum_le_sum fun c _ => hF c
      _ = C.card * b ^ n := by simp
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hcard
      _ = b ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem parallelDisk_smallMass (b q N : ℕ) (hb : 2 * b ≤ 2 ^ q)
    (r : ℝ) (hr : 0 ≤ r) :
    (∑ i ∈ Finset.range N,
      (b : ℝ) ^ (i + 2) * (r / (2 : ℝ) ^ (i + 1)) ^ q) ≤
      (b : ℝ) * r ^ q := by
  have hb' : (2 : ℝ) * b ≤ (2 : ℝ) ^ q := by exact_mod_cast hb
  have hratio : (b : ℝ) / (2 : ℝ) ^ q ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).2 (by linarith)
  have heq (j : ℕ) :
      (b : ℝ) ^ (j + 1) * (r / (2 : ℝ) ^ j) ^ q =
        ((b : ℝ) * r ^ q) * ((b : ℝ) / (2 : ℝ) ^ q) ^ j := by
    rw [pow_succ, div_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j q]
    ring
  have hg (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) + (1 / 2 : ℝ) ^ n = 1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [pow_succ (1 / 2 : ℝ) n]
  have hm : 0 ≤ (b : ℝ) * r ^ q := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((b : ℝ) * r ^ q) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [heq (i + 1)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio (i + 1)) hm
    _ = ((b : ℝ) * r ^ q) * (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ (b : ℝ) * r ^ q := by
      have hle : (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := by
        linarith [hg N, show 0 ≤ (1 / 2 : ℝ) ^ N by positivity]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hm

theorem parallelDisk_dyadic_certificate {S : Set RealL2} [Fintype S]
    {b q : ℕ} (hd : DoublingAtMost S b) (hb : 2 * b ≤ 2 ^ q) :
    ∃ j : S → ℕ,
      (∀ n (x : S), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n) ∧
      ∀ n (x : S) (A : Finset S), (∀ y ∈ A, dist y x < parallelDisk_scale n) →
        (∑ y ∈ A, (min (parallelDisk_scale n) (parallelDisk_scale (j y))) ^ q) ≤
          2 * b * (parallelDisk_scale n) ^ q := by
  classical
  obtain ⟨j, hcov, hsep⟩ := parallelDisk_birth S
  refine ⟨j, hcov, ?_⟩
  intro n x A hball
  let g (k : ℕ) (y : S) : ℝ :=
    if j y ≤ n+k then (parallelDisk_scale (n+k))^q else 0
  have hg (k : ℕ) (y : S) : 0 ≤ g k y := by
    dsimp [g]
    split_ifs
    · exact pow_nonneg (parallelDisk_scale_pos _).le _
    · exact le_rfl
  have count (k : ℕ) : (∑ y ∈ A, g k y) ≤
      (b : ℝ)^(k+1) * (parallelDisk_scale (n+k))^q := by
    let T := A.filter (fun y => j y ≤ n+k)
    have hT : T.card ≤ b^(k+1) := by
      apply parallelDisk_pack hd (parallelDisk_scale (n+k)) (k+1)
        (parallelDisk_scale n) (parallelDisk_scale_pos n) _ x T
      · intro y hy
        exact hball y (Finset.mem_filter.mp hy).1
      · intro u hu v hv
        exact hsep (n+k) u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      · rw [parallelDisk_scale_add, pow_succ]
        apply le_of_eq
        field_simp
        <;> ring
    calc
      _ = ∑ _y ∈ T, (parallelDisk_scale (n+k))^q := by
        simp only [T, Finset.sum_filter, g]
      _ = (T.card : ℝ) * (parallelDisk_scale (n+k))^q := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
        (pow_nonneg (parallelDisk_scale_pos _).le _)
  let M := ∑ y ∈ A, j y
  have hw (y : S) (hy : y ∈ A) :
      (min (parallelDisk_scale n) (parallelDisk_scale (j y)))^q ≤
        g 0 y + ∑ i ∈ Finset.range M, g (i+1) y := by
    have hm := le_min (parallelDisk_scale_pos n).le (parallelDisk_scale_pos (j y)).le
    by_cases h : j y ≤ n
    · have hl := pow_le_pow_left₀ hm (min_le_left (parallelDisk_scale n)
          (parallelDisk_scale (j y))) q
      have hz : g 0 y = (parallelDisk_scale n)^q := by simp [g, h]
      rw [hz]
      exact hl.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg (i+1) y))
    · let i := j y - n - 1
      have hM : j y ≤ M := Finset.single_le_sum (fun z _ => Nat.zero_le (j z)) hy
      have hie : n+(i+1) = j y := by dsimp [i]; omega
      have hiM : i < M := by dsimp [i]; omega
      have ht := Finset.single_le_sum (s := Finset.range M) (f := fun k => g (k+1) y)
        (fun k _ => hg (k+1) y) (Finset.mem_range.mpr hiM)
      have hz : g (i+1) y = (parallelDisk_scale (j y))^q := by simp [g, hie]
      rw [hz] at ht
      exact ((pow_le_pow_left₀ hm (min_le_right ..) q).trans ht).trans
        (le_add_of_nonneg_left (hg 0 y))
  calc
    _ ≤ ∑ y ∈ A, (g 0 y + ∑ i ∈ Finset.range M, g (i+1) y) :=
      Finset.sum_le_sum hw
    _ = (∑ y ∈ A, g 0 y) + ∑ i ∈ Finset.range M, ∑ y ∈ A, g (i+1) y := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ (b : ℝ)^(0+1 : ℕ) * (parallelDisk_scale (n+0))^q +
        ∑ i ∈ Finset.range M, (b : ℝ)^((i+1)+1) * (parallelDisk_scale (n+(i+1)))^q :=
      add_le_add (count 0) (Finset.sum_le_sum fun i _ => count (i+1))
    _ ≤ _ := by
      simp only [Nat.add_zero, Nat.zero_add, pow_one, parallelDisk_scale_add]
      linarith only [parallelDisk_smallMass b q M hb (parallelDisk_scale n)
        (parallelDisk_scale_pos n).le]

theorem parallelDisk_half (n : ℕ) :
    parallelDisk_scale (n+1) = parallelDisk_scale n / 2 := by
  simp only [parallelDisk_scale, pow_succ, div_div]

theorem parallelDisk_nearby {X : Type*} [MetricSpace X]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (t : ℝ) (ht : 0 < t) (ht4 : t ≤ 4) (x : X) :
    ∃ y : X, t / 2 ≤ parallelDisk_scale (j y) ∧ dist y x < t := by
  classical
  have H := parallelDisk_scale_small t ht
  let n := Nat.find H
  have hn : parallelDisk_scale n ≤ t := Nat.find_spec H
  have hlo : t / 2 ≤ parallelDisk_scale n := by
    cases he : n with
    | zero =>
      change t / 2 ≤ 4 / (2 : ℝ)^0
      rw [pow_zero, div_one]
      linarith
    | succ k =>
      have hkn : k < Nat.find H := by change k < n; omega
      have hk : ¬ parallelDisk_scale k ≤ t := Nat.find_min H hkn
      rw [parallelDisk_half]
      linarith [lt_of_not_ge hk]
  obtain ⟨y, hj, hy⟩ := hcov n x
  refine ⟨y, hlo.trans (parallelDisk_scale_anti hj), ?_⟩
  rw [dist_comm]
  exact hy.trans_le hn

theorem parallelDisk_inset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) (hv : ‖v‖ ≤ R) :
    ∃ w : V, dist w v ≤ t ∧ ∀ u : V, dist u w ≤ t → ‖u‖ ≤ R := by
  have hR : 0 < R := lt_of_lt_of_le ht htR
  let s := t / R
  have hs : 0 ≤ s := div_nonneg ht.le hR.le
  have hs1 : s ≤ 1 := (div_le_one hR).2 htR
  have hmul : s * R = t := div_mul_cancel₀ t hR.ne'
  refine ⟨(1-s) • v, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm]
    have he : v - (1-s) • v = s • v := by rw [sub_smul, one_smul]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hv hs).trans hmul.le
  · intro u hu
    have h := dist_triangle u ((1-s) • v) (0 : V)
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs1)] at h
    have h' := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs1)
    nlinarith only [h, hu, h', hmul]

theorem parallelDisk_ball {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : X → ℕ)
    (hcov : ∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n)
    (x : X) (v : V) (hv : ‖v‖ ≤ parallelDisk_scale (j x))
    (r : ℝ) (hr : 0 < r) (hr16 : r ≤ 16) :
    ∃ (y : X) (w : V), ∀ u : V, dist u w ≤ r/8 →
      ‖u‖ ≤ parallelDisk_scale (j y) ∧ dist y x + dist u v < r := by
  by_cases h : r/8 ≤ parallelDisk_scale (j x)
  · obtain ⟨w, hw, hin⟩ := parallelDisk_inset v (by linarith : 0 < r/8) h hv
    refine ⟨x, w, fun u hu => ⟨hin u hu, ?_⟩⟩
    rw [dist_self, zero_add]
    linarith [dist_triangle u w v]
  · obtain ⟨y, hy, hxy⟩ :=
      parallelDisk_nearby j hcov (r/4) (by linarith) (by linarith) x
    refine ⟨y, 0, ?_⟩
    intro u hu
    have hn : ‖u‖ ≤ r/8 := by simpa using hu
    constructor
    · linarith only [hn, hy]
    · have htri := dist_triangle u (0 : V) v
      simp only [dist_zero_right, dist_zero_left] at htri
      linarith

open MeasureTheory
open scoped ENNReal

theorem parallelDisk_fiber_volume {X V : Type*} [Fintype X]
    [PseudoMetricSpace V] [MeasurableSpace V] (μ : Measure V) (q : ℕ)
    (hvol : ∀ (w : V) (s : ℝ), 0 ≤ s →
      μ (Metric.closedBall w s) = ENNReal.ofReal (s ^ q))
    (o v : V) (R : X → ℝ) (hR : ∀ x, 0 ≤ R x) (r U : ℝ) (hr : 0 ≤ r)
    (F : X → Set V) (A : Finset X)
    (hown : ∀ x, F x ⊆ Metric.closedBall o (R x))
    (hvert : ∀ x, F x ⊆ Metric.closedBall v r)
    (hout : ∀ x, x ∉ A → F x = ∅)
    (hcap : (∑ x ∈ A, (min r (R x)) ^ q) ≤ U)
    (hinside : ∃ (y : X) (w : V), Metric.closedBall w (r / 8) ⊆ F y) :
    ENNReal.ofReal ((r / 8) ^ q) ≤ (∑ x : X, μ (F x)) ∧
      (∑ x : X, μ (F x)) ≤ ENNReal.ofReal U := by
  classical
  have hb (x : X) : μ (F x) ≤ ENNReal.ofReal ((min r (R x)) ^ q) := by
    rcases le_total r (R x) with h | h
    · rw [min_eq_left h, ← hvol v r hr]
      exact measure_mono (hvert x)
    · rw [min_eq_right h, ← hvol o (R x) (hR x)]
      exact measure_mono (hown x)
  have hsum (C : Finset X) :
      (∑ x ∈ C, ENNReal.ofReal ((min r (R x)) ^ q)) =
        ENNReal.ofReal (∑ x ∈ C, (min r (R x)) ^ q) := by
    induction C using Finset.induction_on with
    | empty => simp
    | insert x C hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih,
        ENNReal.ofReal_add (pow_nonneg (le_min hr (hR x)) q)
          (Finset.sum_nonneg fun y _ => pow_nonneg (le_min hr (hR y)) q)]
  constructor
  · obtain ⟨y, w, hy⟩ := hinside
    rw [← hvol w (r / 8) (by linarith)]
    exact (measure_mono hy).trans (Finset.single_le_sum
      (f := fun z => μ (F z)) (fun _ _ => bot_le) (Finset.mem_univ y))
  · calc
      (∑ x : X, μ (F x)) = ∑ x ∈ A, μ (F x) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ A)
        intro x _ hx
        simp [hout x hx]
      _ ≤ ∑ x ∈ A, ENNReal.ofReal ((min r (R x)) ^ q) :=
        Finset.sum_le_sum fun x _ => hb x
      _ = _ := hsum A
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcap

theorem parallelDisk_common_slice {X V Y : Type*} [Fintype X]
    [PseudoMetricSpace V] [MeasurableSpace V]
    (μ : Measure V) (o : V) (t : ℝ) (R : X → ℝ) (hR : ∀ x, t ≤ R x)
    (put : X → V → Y) (G : Set Y)
    (hloss : (∑ x : X, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) <
      μ (Metric.ball o t)) :
    ∃ v ∈ Metric.ball o t, ∀ x, put x v ∈ G := by
  classical
  let bad (x : X) : Set V := {v | dist v o ≤ R x ∧ put x v ∉ G}
  let B (A : Finset X) : Set V := {v | ∃ x ∈ A, v ∈ bad x}
  have hub (A : Finset X) : μ (B A) ≤ ∑ x ∈ A, μ (bad x) := by
    induction A using Finset.induction_on with
    | empty => simp [B]
    | insert x A hx ih =>
      have hsub : B (insert x A) ⊆ bad x ∪ B A := by
        intro v hv
        obtain ⟨y, hy, hvy⟩ := hv
        rcases Finset.mem_insert.mp hy with he | hy'
        · exact Or.inl (by simpa only [he] using hvy)
        · exact Or.inr ⟨y, hy', hvy⟩
      calc
        μ (B (insert x A)) ≤ μ (bad x ∪ B A) := measure_mono hsub
        _ ≤ μ (bad x) + μ (B A) := measure_union_le _ _
        _ ≤ _ := by
          rw [Finset.sum_insert hx]
          exact add_le_add le_rfl ih
  by_contra hno
  have hsub : Metric.ball o t ⊆ B Finset.univ := by
    intro v hv
    by_contra hn
    apply hno
    refine ⟨v, hv, fun x => ?_⟩
    by_contra hx
    exact hn ⟨x, Finset.mem_univ x, (Metric.mem_ball.mp hv).le.trans (hR x), hx⟩
  exact (not_le_of_gt hloss) ((measure_mono hsub).trans (hub Finset.univ))

theorem parallelDisk_conull_restrict {S : Set RealL2} [Fintype S] {V Y : Type*}
    [PseudoMetricSpace V] [MeasurableSpace V] [PseudoMetricSpace Y]
    (μ : Measure V) (o : V) (hpos : ∀ t : ℝ, 0 < t → 0 < μ (Metric.ball o t))
    (R : S → ℝ) (hR : ∀ x, 0 < R x)
    (put : S → V → Y) (hslice : ∀ v x y, dist (put x v) (put y v) = dist x y)
    (G : Set Y)
    (hnull : (∑ x : S, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) = 0)
    (k : ℕ) (f : G → EuclideanSpace ℝ (Fin k))
    (a D : ℝ) (ha : 0 < a) (hD : 1 ≤ D)
    (hf : ∀ x y : G, a * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * a * dist x y) :
    AdmitsBiLipschitzEmbedding S k := by
  classical
  have hmin (A : Finset S) : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ A, t ≤ R x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert x A hx ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨min t (R x), lt_min ht (hR x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · rw [he]
        exact min_le_right ..
      · exact (min_le_left ..).trans (h y hy')
  obtain ⟨t, ht, h⟩ := hmin Finset.univ
  obtain ⟨v, _, hv⟩ := parallelDisk_common_slice μ o t R
    (fun x => h x (Finset.mem_univ x)) put G (by rw [hnull]; exact hpos t ht)
  let g (x : S) : G := ⟨put x v, hv x⟩
  refine ⟨fun x => f (g x), a, ha, D, hD, ?_⟩
  intro x y
  have he : dist (g x) (g y) = dist x y := hslice v x y
  simpa only [he] using hf (g x) (g y)
```
