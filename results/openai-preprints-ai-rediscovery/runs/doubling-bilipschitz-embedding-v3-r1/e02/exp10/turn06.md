REPORT:

Neither `answer_P` nor `answer_notP` was proved. The one-step estimate compiled in Lean with **better constants than requested**: the partition weights are \(2/t\)-Lipschitz, and the energy removed lies between \(15\|\Delta p\|^2/16\) and \(17\|\Delta p\|^2/16\). There is also a concrete obstruction to iteration: **the residual image can be non-doubling even when the source embeds bi-Lipschitzly in the real line**.

**What the checked step gives.** Take a nonempty \(b\)-doubling set of diameter at most \(R>0\), and fix \(o\) in the set. Four doubling iterations starting at radius \(2R\) give a cover by \(1\le M\le b^4\) balls of radius \(R/8\). Put \(t=R/(64M)\). Choose \(n\) with \(2^n(t/8)>R\); the same covering lemma gives a \(t/8\)-net of at most \(b^n\) points. Let \(V\) be the span of those points translated by \(-o\). In the orthogonal decomposition \(x-o=p_x+v_x\) with \(p_x\in V\), the distance to \(V\) is at most the distance to the nearest translated net point, so \(\|v_x\|\le t/8\). Use \(X=p(S)\), **not the whole span**, as the projected metric space. Projecting the coarse centers gives the required cover of \(X\) since orthogonal projection is nonexpansive. The iterated cover was checked in Lean; this specialization to a fine-net span is a mathematical argument.

At a fixed \(p\), each coarse center spoils at most one of the \(2M\) radii: the radii are \(4t\) apart, and a radius is spoiled only when its distance from the center-to-\(p\) distance is strictly less than \(t\). At each of the at least \(M\) remaining radii, all center membership tests, hence the first-center label, are constant on the open \(t\)-ball about \(p\). Consequently the vector \(A(p)\) of clipped cell depths has squared norm at least \(Mt^2\). For two points, each row of their depth difference has at most two nonzero entries, each bounded by the distance of the points. Thus \(\|\Delta A\|^2\le 4M\|\Delta p\|^2\). For \(W=A/\|A\|\), the normalization identity
\[
\|\Delta A\|^2=(\|A_x\|-\|A_y\|)^2+\|A_x\|\|A_y\|\|\Delta W\|^2
\]
gives the claimed \(2/t\) constant.

For \(T(x)=(W_{ji}(p_x)v_x)_{ji}\), the checked identity is
\[
\|\Delta T\|^2=\|\Delta v\|^2+\langle v_x,v_y\rangle\|\Delta W\|^2 .
\]
The absolute value of the last term is at most \((t/8)^2(2\|\Delta p\|/t)^2=\|\Delta p\|^2/16\). Subtracting from the original squared chord gives the stated \(15/16,17/16\) bounds. Points sharing a label in a row have projected distance less than \(R/2\), since that row's radius is less than \(R/4\). Their normal distance is at most \(t/4\le R/4\); Pythagoras bounds the pullback cell diameter by \(\sqrt{5}R/4<3R/4\). The checked telescope sums these charges without multiplying distortions, **conditional on having successive steps**.

**Why recursion on the residual metric fails (argument, not Lean-checked).** The following example makes the problem occur inside a single pullback cell. Choose orthonormal vectors \(e_0,e_{n,k}\) in `RealL2`, for \(n\ge1\) and \(1\le k\le n\). Put \(L=2^{-11}\). Subdivide each interval \((2^{-n-1}L,2^{-n}L)\) into \(n\) equal intervals of length \(2\delta_n\), with midpoints \(s_{n,k}\). Take the set
\[
S=\{0,e_0\}\ \cup\
  \{s_{n,k}e_0+\delta_n e_{n,k}:n\ge1,\ 1\le k\le n\}.
\]

1. Projection onto \(e_0\) is bi-Lipschitz on \(S\). For two distinct midpoints, their horizontal separation is at least the sum of their interval half-lengths, by disjoint interiors. This remains true for the endpoints \(0,1\) assigned half-length zero. The normal difference is therefore at most the horizontal difference. The source distance lies between the horizontal distance and \(\sqrt2\) times that distance. In any open \(r\)-ball, \(r/2\)-separated points consequently have horizontal separation greater than \(r/4\) in an interval of length \(2r\). There are at most eight, so a maximal such family covers by open \(r/2\)-balls. Thus \(b=8\) suffices.
2. The diameter is \(R=1\): at horizontal coordinate \(s\) the normal norm is at most \(\min(s,1-s)\), so the entire set lies in the closed ball of radius \(1/2\) about \(e_0/2\), and the endpoints are distance \(1\) apart. Use \(o=0\) and coarse centers \(0,e_0\). Then \(M=2,\ t=1/128\). These same centers are a fine \(t/8\)-net: every nonendpoint has norm at most \(s_{n,k}+\delta_n\le L<1/1024=t/8\). Their span is the horizontal axis. All nonendpoints have the label of \(0\) in every row, since the radii lie in \([1/8,1/4)\).
3. For each fixed \(n\), the \(n\) tips have residual images of norm \(\delta_n\) by unit normalization. Their images are pairwise orthogonal **regardless of the weights**, since their normal directions are orthogonal in every tensor block. They all lie in the ball of radius \(5\delta_n/4\) around \(T(0)=0\), and their pairwise distances are \(\sqrt2\delta_n>5\delta_n/4\). By the triangle inequality, a ball of half that radius cannot contain two. The residual doubling bound would have to be at least \(n\) for every \(n\).
4. With this anchor, enlarging the fine net to any finite \(t/8\)-net in \(S\) does not fix the example. It must include \(e_0\), and its span involves only finitely many tip directions. For all sufficiently large \(n\), projection removes exactly the horizontal component of every tip in group \(n\), so the same packing argument applies.

This rules out invoking the doubling hypothesis again on \(T(S)\), not the one-step charge or \(P\). The source in the example already embeds in \(\mathbb R\). What is missing is a way to use covers in the **original metric** while encoding successive projected energies in a fixed-dimensional target. The telescope alone gives neither that dimension bound nor control of distances after independently rotating child blocks.

**Checked Lean text.** The single-index `weighted_residual_identity` and `weighted_residual_charge` compiled in Turn 1. Below is the self-contained Turn 5 text for the stronger partition result, telescope, and iterated cover; it compiled with only linter warnings.

```lean
noncomputable def clippedCellDepth {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) : ℝ :=
  sInf (insert t ((fun z : X => dist x z) '' Cᶜ))

theorem le_clippedCellDepth_iff {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) (a : ℝ) :
    a ≤ clippedCellDepth t C x ↔ a ≤ t ∧ ∀ z, z ∉ C → a ≤ dist x z := by
  let A : Set ℝ := insert t ((fun z : X => dist x z) '' Cᶜ)
  have hb : BddBelow A := by
    refine ⟨min t 0, ?_⟩
    rintro u (rfl | ⟨z, _, rfl⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans dist_nonneg
  change a ≤ sInf A ↔ _
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)), fun z hz =>
      h.trans (csInf_le hb (Or.inr ⟨z, hz, rfl⟩))⟩
  · rintro ⟨ht, hd⟩
    apply le_csInf (show A.Nonempty from ⟨t, Or.inl rfl⟩)
    rintro u (rfl | ⟨z, hz, rfl⟩)
    · exact ht
    · exact hd z hz

theorem clippedCellDepth_lip {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x y : X) :
    |clippedCellDepth t C x - clippedCellDepth t C y| ≤ dist x y := by
  have one (p q : X) : clippedCellDepth t C p - dist p q ≤ clippedCellDepth t C q := by
    obtain ⟨ht, hd⟩ := (le_clippedCellDepth_iff t C p _).mp le_rfl
    apply (le_clippedCellDepth_iff ..).mpr
    constructor
    · linarith [show 0 ≤ dist p q from dist_nonneg]
    · intro z hz
      linarith [hd z hz, dist_triangle p q z]
  have h := one y x
  rw [dist_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x y]⟩

theorem partition_padded_radii (M : ℕ) (u : Fin M → ℝ) (s t : ℝ) (ht : 0 < t) :
    ∃ good : Finset (Fin (2*M)), M ≤ good.card ∧
      ∀ j ∈ good, ∀ i, t ≤ |u i - (s + 4*(j.val : ℝ)*t)| := by
  classical
  let bad (i : Fin M) := Finset.univ.filter
    (fun j : Fin (2*M) => |u i - (s + 4*(j.val : ℝ)*t)| < t)
  have single (i : Fin M) : (bad i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have H (a b : Fin (2*M)) (ha : a ∈ bad i) (hb : b ∈ bad i)
        (hab : a.val < b.val) : False := by
      have hgap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      have h1 : |u i - (s + 4*(a.val : ℝ)*t)| < t := (Finset.mem_filter.mp ha).2
      have h2 : |u i - (s + 4*(b.val : ℝ)*t)| < t := (Finset.mem_filter.mp hb).2
      nlinarith only [(abs_lt.mp h1).2, (abs_lt.mp h2).1,
        mul_le_mul_of_nonneg_right hgap ht.le, ht]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact H _ _ hj hk h
    · exact H _ _ hk hj h
  let B := Finset.univ.biUnion bad
  have hB : B.card ≤ M := calc
    B.card ≤ ∑ i : Fin M, (bad i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum (fun i _ => single i)
    _ = M := by simp
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro j hj i
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

theorem normalize_padded_partition
    {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (M : ℕ) (hM : 0 < M) (t : ℝ) (ht : 0 < t)
    (label : X → Fin (2*M) → I) (A : X → Fin (2*M) → I → ℝ)
    (hout : ∀ x j i, i ≠ label x j → A x j i = 0)
    (hlip : ∀ x y j i, |A x j i - A y j i| ≤ dist x y)
    (hpad : ∀ x, ∃ G : Finset (Fin (2*M)), M ≤ G.card ∧
      ∀ j ∈ G, t ≤ A x j (label x j)) :
    ∃ W : X → Fin (2*M) → I → ℝ,
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      ∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2 := by
  classical
  let E (x : X) := ∑ j, ∑ i, (A x j i)^2
  let N (x : X) := Real.sqrt (E x)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have low (x : X) : (M : ℝ) * t^2 ≤ E x := by
    obtain ⟨G, hG, hp⟩ := hpad x
    calc
      (M : ℝ) * t^2 ≤ (G.card : ℝ) * t^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (sq_nonneg _)
      _ = ∑ _j ∈ G, t^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ∑ i, (A x j i)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (pow_le_pow_left₀ ht.le (hp j hj) 2).trans
          (Finset.single_le_sum (f := fun i => (A x j i)^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ (label x j)))
      _ ≤ E x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        (fun j _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have epos (x : X) : 0 < E x := (mul_pos hm (sq_pos_of_pos ht)).trans_le (low x)
  have hn (x : X) : 0 < N x := Real.sqrt_pos.2 (epos x)
  have nsq (x : X) : (N x)^2 = E x := Real.sq_sqrt (epos x).le
  let W (x : X) (j : Fin (2*M)) (i : I) := A x j i / N x
  have unit (x : X) : (∑ j, ∑ i, (W x j i)^2) = 1 := by
    simp only [W, div_pow, ← Finset.sum_div]
    change E x / (N x)^2 = 1
    rw [nsq, div_self (epos x).ne']
  refine ⟨W, unit, fun x j i hi => by simp [W, hout x j i hi], ?_⟩
  intro x y
  have row (j : Fin (2*M)) :
      (∑ i, (A x j i - A y j i)^2) ≤ (dist x y)^2 + (dist x y)^2 := by
    calc
      _ ≤ ∑ i, ((if i = label x j then (dist x y)^2 else 0) +
                 (if i = label y j then (dist x y)^2 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (A x j i - A y j i)^2 ≤ (dist x y)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlip x y j i) 2
        by_cases hx : i = label x j <;> by_cases hy : i = label y j
        · simpa only [if_pos hx, if_pos hy] using
            h.trans (le_add_of_nonneg_right (sq_nonneg (dist x y)))
        · simpa only [if_pos hx, if_neg hy, add_zero] using h
        · simpa only [if_neg hx, if_pos hy, zero_add] using h
        · simp [hx, hy, hout x j i hx, hout y j i hy]
      _ = _ := by simp [Finset.sum_add_distrib]
  have upper : (∑ j, ∑ i, (A x j i - A y j i)^2) ≤ 4*(M : ℝ)*(dist x y)^2 := by
    calc
      _ ≤ ∑ _j : Fin (2*M), ((dist x y)^2 + (dist x y)^2) :=
        Finset.sum_le_sum fun j _ => row j
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have undo (z : X) (j : Fin (2*M)) (i : I) : N z * W z j i = A z j i := by
    dsimp only [W]
    field_simp [(hn z).ne']
  have term (j : Fin (2*M)) (i : I) :
      (A x j i - A y j i)^2 =
        (N x * N y) * (W x j i - W y j i)^2 +
        (N x - N y) * (N x * (W x j i)^2 - N y * (W y j i)^2) := by
    rw [← undo x j i, ← undo y j i]
    ring
  let Q := ∑ j, ∑ i, (W x j i - W y j i)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have split : (∑ j, ∑ i, (A x j i - A y j i)^2) =
      (N x * N y) * Q + (N x - N y)^2 := by
    dsimp only [Q]
    simp_rw [term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      unit, mul_one] <;> ring
  have prodlow : (M : ℝ)*t^2 ≤ N x * N y := by
    rcases le_total (N x) (N y) with h | h
    · nlinarith only [low x, nsq x, mul_le_mul_of_nonneg_left h (hn x).le]
    · nlinarith only [low y, nsq y, mul_le_mul_of_nonneg_right h (hn y).le]
  have key : (M : ℝ) * (Q * t^2) ≤ (M : ℝ) * (4*(dist x y)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right prodlow hQ, split, upper, sq_nonneg (N x - N y)]
  have canceled : Q * t^2 ≤ 4*(dist x y)^2 := by
    by_contra! h
    exact (not_lt_of_ge key) (mul_lt_mul_of_pos_left h hm)
  change Q ≤ _
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [canceled]

theorem first_center_unit_weights {X : Type*} [PseudoMetricSpace X]
    (M : ℕ) (hM : 0 < M) (s t : ℝ) (ht : 0 < t) (c : Fin M → X)
    (cover : ∀ x, ∃ i, dist x (c i) < s) :
    ∃ label : X → Fin (2*M) → Fin M, ∃ W : X → Fin (2*M) → Fin M → ℝ,
      (∀ x j, dist x (c (label x j)) < s + 4*(j.val : ℝ)*t) ∧
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      ∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2 := by
  classical
  let ρ (j : Fin (2*M)) : ℝ := s + 4*(j.val : ℝ)*t
  let F (x : X) (j : Fin (2*M)) := Finset.univ.filter (fun i => dist x (c i) < ρ j)
  have base (j : Fin (2*M)) : s ≤ ρ j := by
    change s ≤ s + 4*(j.val : ℝ)*t
    exact le_add_of_nonneg_right (by positivity)
  have ne (x : X) (j : Fin (2*M)) : (F x j).Nonempty := by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le (base j)⟩⟩
  let label (x : X) (j : Fin (2*M)) := (F x j).min' (ne x j)
  have inside (x : X) (j : Fin (2*M)) : dist x (c (label x j)) < ρ j :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (ne x j))).2
  have stable (x : X) (j : Fin (2*M)) (hj : ∀ i, t ≤ |dist x (c i) - ρ j|)
      (y : X) (hd : dist x y < t) : label x j = label y j := by
    have eqF : F x j = F y j := by
      ext i
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hj i
      by_cases hx : dist x (c i) < ρ j
      · rw [abs_of_nonpos (sub_nonpos.mpr hx.le)] at h
        have tri := dist_triangle y x (c i)
        rw [dist_comm y x] at tri
        exact ⟨fun _ => by linarith, fun _ => hx⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))] at h
        exact ⟨fun h' => (hx h').elim, fun hy => by linarith [dist_triangle x y (c i)]⟩
    have aux (a b : Finset (Fin M)) (ha : a.Nonempty) (hb : b.Nonempty) (h : a = b) :
        a.min' ha = b.min' hb := by subst b; rfl
    exact aux _ _ _ _ eqF
  let C (j : Fin (2*M)) (i : Fin M) : Set X := {z | label z j = i}
  let A (x : X) (j : Fin (2*M)) (i : Fin M) := clippedCellDepth t (C j i) x
  have outside (x : X) (j : Fin (2*M)) (i : Fin M) (hi : i ≠ label x j) :
      A x j i = 0 := by
    have hx : x ∉ C j i := fun h => hi h.symm
    have ub := ((le_clippedCellDepth_iff t (C j i) x _).mp le_rfl).2 x hx
    apply le_antisymm (by simpa only [dist_self] using ub)
    exact (le_clippedCellDepth_iff ..).mpr ⟨ht.le, fun _ _ => dist_nonneg⟩
  have padded (x : X) : ∃ G : Finset (Fin (2*M)), M ≤ G.card ∧
      ∀ j ∈ G, t ≤ A x j (label x j) := by
    obtain ⟨G, hG, hg⟩ := partition_padded_radii M (fun i => dist x (c i)) s t ht
    refine ⟨G, hG, ?_⟩
    intro j hj
    apply (le_clippedCellDepth_iff ..).mpr
    refine ⟨le_rfl, ?_⟩
    intro z hz
    apply le_of_not_gt
    intro hd
    exact hz (stable x j (hg j hj) z hd).symm
  obtain ⟨W, unit, supp, lip⟩ := normalize_padded_partition M hM t ht label A outside
    (fun x y j i => clippedCellDepth_lip t (C j i) x y) padded
  exact ⟨label, W, inside, unit, supp, lip⟩

theorem partition_residual_identity
    {J I E : Type*} [Fintype J] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : E) (w z : J → I → ℝ)
    (hw : (∑ j, ∑ i, (w j i)^2) = 1) (hz : (∑ j, ∑ i, (z j i)^2) = 1) :
    (∑ j, ∑ i, ‖w j i • v - z j i • u‖^2) =
      ‖v - u‖^2 + (∑ j, ∑ i, (w j i - z j i)^2) * inner ℝ v u := by
  have term (j : J) (i : I) :
      ‖w j i • v - z j i • u‖^2 =
        (w j i)^2 * (‖v‖^2 - inner ℝ v u) +
        (z j i)^2 * (‖u‖^2 - inner ℝ v u) +
        (w j i - z j i)^2 * inner ℝ v u := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [term]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hw, hz, one_mul, norm_sub_sq_real]
  ring

theorem partition_projection_step
    {Y X E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Y → X) (v : Y → E) (M : ℕ) (hM : 0 < M) (R t : ℝ)
    (ht : 0 < t) (hscale : 64*(M : ℝ)*t = R)
    (c : Fin M → X) (cover : ∀ x, ∃ i, dist x (c i) < R/8)
    (hv : ∀ y, ‖v y‖ ≤ t/8)
    (horth : ∀ x y, dist x y ^ 2 = dist (p x) (p y) ^ 2 + ‖v x - v y‖^2) :
    ∃ label : X → Fin (2*M) → Fin M, ∃ W : X → Fin (2*M) → Fin M → ℝ,
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      (∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2) ∧
      (∀ x y j, label (p x) j = label (p y) j → dist x y < 3*R/4) ∧
      ∀ x y, let a := dist (p x) (p y)
             let e := ∑ j, ∑ i, ‖W (p x) j i • v x - W (p y) j i • v y‖^2
             15*a^2/16 ≤ dist x y ^ 2 - e ∧ dist x y ^ 2 - e ≤ 17*a^2/16 := by
  obtain ⟨label, W, inside, unit, supp, lip⟩ :=
    first_center_unit_weights M hM (R/8) t ht c cover
  refine ⟨label, W, unit, supp, lip, ?_, ?_⟩
  · intro x y j same
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    have htR : t ≤ R := by
      nlinarith only [mul_le_mul_of_nonneg_right hm ht.le, hscale, ht]
    have hR := ht.trans_le htR
    have hj : (j.val : ℝ) < 2*(M : ℝ) := by exact_mod_cast j.isLt
    have rad : R/8 + 4*(j.val : ℝ)*t < R/4 := by
      nlinarith only [mul_lt_mul_of_pos_right hj ht, hscale]
    have hx := inside (p x) j
    rw [same] at hx
    have hy := inside (p y) j
    have hor : dist (p x) (p y) ≤ R/2 := by
      have tri := dist_triangle (p x) (c (label (p y) j)) (p y)
      rw [dist_comm (c (label (p y) j)) (p y)] at tri
      linarith only [tri, hx, hy, rad]
    have ver : ‖v x - v y‖ ≤ R/4 := by
      linarith only [norm_sub_le (v x) (v y), hv x, hv y, htR]
    by_contra! h
    have L := pow_le_pow_left₀ (show (0:ℝ) ≤ 3*R/4 by positivity) h 2
    have U := pow_le_pow_left₀ dist_nonneg hor 2
    have Z := pow_le_pow_left₀ (norm_nonneg _) ver 2
    nlinarith only [L, U, Z, horth x y, sq_pos_of_pos hR]
  · intro x y
    have hi : |inner ℝ (v x) (v y)| ≤ (t/8)*(t/8) :=
      (abs_real_inner_le_norm (v x) (v y)).trans
        (mul_le_mul (hv x) (hv y) (norm_nonneg _) (by positivity))
    have hs : 0 ≤ ∑ j, ∑ i, (W (p x) j i - W (p y) j i)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb := mul_le_mul (lip (p x) (p y)) hi (abs_nonneg _) (sq_nonneg _)
    rw [← abs_of_nonneg hs, ← abs_mul] at hb
    have hc : (2 * dist (p x) (p y) / t)^2 * (t/8*(t/8)) = dist (p x) (p y)^2/16 := by
      field_simp [ht.ne'] <;> ring
    rw [hc, abs_le] at hb
    dsimp only
    rw [partition_residual_identity _ _ _ _ (unit (p x)) (unit (p y)), horth x y]
    constructor <;> linarith [hb.1, hb.2]

theorem partition_energy_telescope (e q : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, 15*q i/16 ≤ e i - e (i+1) ∧ e i - e (i+1) ≤ 17*q i/16) :
    15*(∑ i ∈ Finset.range n, q i)/16 ≤ e 0 - e n ∧
    e 0 - e n ≤ 17*(∑ i ∈ Finset.range n, q i)/16 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨c, d⟩ := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    constructor <;> linarith

theorem partition_doubling_cover (S : Set RealL2) (b : ℕ) (hb : DoublingAtMost S b)
    (x : S) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ cs : Finset S, cs.card ≤ b^n ∧
      ∀ y : S, dist y x < (2:ℝ)^n*a → ∃ c ∈ cs, dist y c < a := by
  classical
  induction n generalizing x with
  | zero =>
    exact ⟨{x}, by simp, fun y hy => ⟨x, by simp, by simpa using hy⟩⟩
  | succ n ih =>
    obtain ⟨cs, hcs, cover⟩ := hb x ((2:ℝ)^(n+1)*a) (by positivity)
    choose ns hnc hnd using ih
    refine ⟨cs.biUnion ns, ?_, ?_⟩
    · calc
        _ ≤ ∑ c ∈ cs, (ns c).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ cs, b^n := Finset.sum_le_sum fun c _ => hnc c
        _ = cs.card * b^n := by simp [nsmul_eq_mul]
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hcs
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := cover y hy
      rw [pow_succ] at hyc
      obtain ⟨z, hz, hyz⟩ := hnd c y (by linarith only [hyc])
      exact ⟨z, Finset.mem_biUnion.mpr ⟨c, hc, hz⟩, hyz⟩
```
