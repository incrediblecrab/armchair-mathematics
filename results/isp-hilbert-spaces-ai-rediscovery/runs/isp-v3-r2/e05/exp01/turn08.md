REPORT:

Neither `answer_P` nor `answer_notP` is proved. The fixed-schedule criterion works in both directions for a cyclic operator, with the coordinate \(a\) chosen from a cyclic orthonormal basis. The missing step is to produce a single schedule and positive constants that work at every horizon without assuming an invariant subspace. There is also an obstruction: if \(T^*\) has no eigenvalues, then **every feasible schedule must satisfy \(m_j\to\infty\)**. This holds even when the witness changes at every horizon.

**Exact finite-horizon test.** Let \(e\) be a cyclic unit vector, \(E_m=\operatorname{span}\{e,Te,\ldots,T^{m-1}e\}\), and \(P_m\) its orthogonal projection. Write \(A=T^*\). At stage \(j\), the stated matrix inequality is equivalent to
\[
\operatorname{dist}\bigl(P_{m_j}a,\operatorname{span}\{P_{m_j}A^ky:0\le k\le j\}\bigr)\ge c.
\]
Indeed, test the quadratic form on a vector whose last coordinate is \(1\), varying all other coefficients. Conversely, divide by the last coordinate when it is nonzero; when it is zero the quadratic form is already a squared norm.

One can eliminate \(y\) from a whole finite horizon. For \(c,\delta>0\), horizon \(J\) is feasible **if and only if** there are unit vectors \(x_j\in E_{m_j}\), \(0\le j\le J\), such that
\[
 |\langle x_j,a\rangle|\ge c\quad(0\le j\le J),\qquad
 \operatorname{dist}\!\left(e,\operatorname{span}\{T^kx_j:0\le k\le j\le J\}\right)\ge\delta .
\]
For the forward implication, take \(x_j\) to be the normalized residual of \(P_{m_j}a\) from the projected column span. It has the required pairing with \(a\), and \(\langle T^kx_j,y\rangle=0\) for \(k\le j\). Thus \(y\) annihilates the joint span \(L\) in the display, and \(\delta\le|\langle e,y\rangle|\le\operatorname{dist}(e,L)\) since \(\|y\|\le1\). Conversely, take \(y=(e-P_L e)/\|e-P_L e\|\). Its pin is exactly \(\operatorname{dist}(e,L)\), and pairing any projected residual at stage \(j\) with \(x_j\) gives the gap \(c\). This also justifies the coordinate cutoff: \(T^kx_j\in E_{m_j+k}\), so even the reconstructed \(y\) lies in \(E_{\max(1,\max_{j\le J}(m_j+j))}\). This cutoff uses the Krylov basis, not an arbitrary ordering of coordinates.

**Why a fixed schedule suffices.** The pinned unit ball is weakly compact. For fixed \(j,p\), the projected residual has finitely many weakly continuous coordinates, so its norm lower bound is weakly closed. Feasibility at every horizon gives the finite intersection property and hence one pinned \(y\) satisfying every stage. Dropping the contractive projection gives \(\|a-p(A)y\|\ge c\) for every polynomial \(p\). Consequently the closed adjoint orbit span \(S\) misses \(a\), while it contains \(y\ne0\). Its orthogonal complement is nonzero, proper, closed, and \(T\)-invariant by the adjoint identity.

**Why the converse holds.** Given a nontrivial closed invariant \(M\), cyclicity gives \(e\notin M\). Some basis coordinate \(a\) satisfies \(P_Ma\ne0\), since otherwise the entire basis would be in \(M^\perp\). Set \(y=P_{M^\perp}e/\|P_{M^\perp}e\|\). Its pin is \(\delta=\|P_{M^\perp}e\|>0\). The adjoint orbit of \(y\) stays in \(M^\perp\), so every unprojected residual has norm at least \(d=\|P_Ma\|>0\). For each \(j\), the unit sphere of \(\operatorname{span}\{a,y,Ay,\ldots,A^jy\}\) is compact. The increasing open sets \(\{v:\|P_mv\|>1/2\}\) cover that sphere, so one \(m_j\) works on the whole sphere. By homogeneity it preserves at least half the norm of every stage-\(j\) residual. Thus \(c=d/2\) works at **all** horizons.

**Why bounded cutoffs fail.** Suppose \(T^*\) has no eigenvalues. Every nonzero \(x\in E_m\) is cyclic: write \(x=q(T)e\) with \(q\ne0\). Factoring \(q\) shows \(q(T)^*\) is injective, so \(q(T)\) has dense range. The polynomial orbit of \(x\) is the image under \(q(T)\) of the dense polynomial orbit of \(e\), hence is dense. Now fix \(m\) and \(\delta>0\). The sets
\[
 \{x:\|e-p(T)x\|<\delta\},\qquad p\in\mathbb C[z],
\]
cover the compact unit sphere of \(E_m\). Take a finite subcover and let \(N\) be its maximum degree. For **every** unit \(x\in E_m\), the distance from \(e\) to \(\operatorname{span}\{T^kx:0\le k\le N\}\) is strictly less than \(\delta\). By the finite-horizon test above, no stage \(j\ge N\) with \(m_j\le m\) can pass, regardless of \(a\) or how small \(c>0\) is. This rules out any bounded subsequence of cutoffs, but not a rapidly growing schedule. The reduction is therefore exact; it does not by itself decide the invariant subspace problem.

**Lean proof text.** The compactness and gap lemmas below compiled in turns 1, 5, and 7; unused tactic alternatives are omitted. The finite-horizon elimination and bounded-cutoff obstruction above are mathematical deductions, not additional Lean-checked theorems.

```lean
open Filter Topology
open scoped BigOperators

theorem fixed_schedule_compact_gap
    {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : Set Y} (hK : IsCompact K) (b : ℕ → V)
    (col : (j : ℕ) → Fin (j + 1) → Y → V)
    (hcol : ∀ j k, Continuous (col j k)) (c : ℝ)
    (h : ∀ J : ℕ, ∃ y ∈ K, ∀ j ≤ J, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖) :
    ∃ y ∈ K, ∀ j : ℕ, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖ := by
  classical
  let F (j : ℕ) : Set Y := ⋂ z : Fin (j + 1) → ℂ,
    {y : Y | c ≤ ‖b j - ∑ k, z k • col j k y‖}
  have hF (j : ℕ) : IsClosed (F j) := by
    apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    fun_prop
  by_contra hn
  have cover : K ⊆ ⋃ j, (F j)ᶜ := by
    intro y hy
    by_contra hout
    apply hn
    refine ⟨y, hy, fun j => ?_⟩
    have hj : y ∈ F j := by
      by_contra hmiss
      exact hout (Set.mem_iUnion.mpr ⟨j, hmiss⟩)
    simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using hj
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun j => (hF j).isOpen_compl) cover
  obtain ⟨y, hy, hall⟩ := h (s.sup id)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hjs, hbad⟩ := Set.mem_iUnion.mp hj
  apply hbad
  simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using
    hall j (Finset.le_sup (f := id) hjs)

noncomputable def weakRieszVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual f)

theorem weakRieszVec_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) (v : H) :
    inner ℂ (weakRieszVec f) v = f v := by
  rw [← InnerProductSpace.toDual_apply_apply]
  simp [weakRieszVec]

theorem continuous_weakRieszVec_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (u : H) :
    Continuous fun f : WeakDual ℂ H => inner ℂ u (B (weakRieszVec f)) := by
  have h (f : WeakDual ℂ H) :
      inner ℂ u (B (weakRieszVec f)) = star (f (ContinuousLinearMap.adjoint B u)) := by
    calc
      _ = inner ℂ (ContinuousLinearMap.adjoint B u) (weakRieszVec f) :=
        (ContinuousLinearMap.adjoint_inner_left B _ _).symm
      _ = (starRingEnd ℂ) (inner ℂ (weakRieszVec f) (ContinuousLinearMap.adjoint B u)) :=
        (inner_conj_symm _ _).symm
      _ = _ := by rw [weakRieszVec_inner]; rfl
  simp_rw [h]
  exact (WeakDual.eval_continuous (ContinuousLinearMap.adjoint B u)).star

theorem weak_projected_schedule_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : Polynomial ℂ → H →L[ℂ] H) (a e : H) (u : ℕ → H) (hu : Orthonormal ℂ u)
    (m : ℕ → ℕ) {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ J : ℕ, ∃ y : H, ‖y‖ ≤ 1 ∧ δ ≤ ‖inner ℂ y e‖ ∧
      ∀ j ≤ J, ∀ p : Polynomial ℂ, p.natDegree ≤ j →
        c^2 ≤ ∑ i ∈ Finset.range (m j), ‖inner ℂ (u i) (a - B p y)‖^2) :
    ∃ y : H, y ≠ 0 ∧ ∀ p : Polynomial ℂ, c ≤ ‖a - B p y‖ := by
  classical
  let K : Set (WeakDual ℂ H) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∩ {f | δ ≤ ‖f e‖}
  have hK : IsCompact K := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) 1).inter_right
    (isClosed_le continuous_const (WeakDual.eval_continuous e).norm)
  let F (j : ℕ) : Set (WeakDual ℂ H) :=
    ⋂ (p : Polynomial ℂ) (_ : p.natDegree ≤ j),
      {f | c^2 ≤ ∑ i ∈ Finset.range (m j), ‖inner ℂ (u i) (a - B p (weakRieszVec f))‖^2}
  have hF (j : ℕ) : IsClosed (F j) := by
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro _
    apply isClosed_le continuous_const
    have hcoord (i : ℕ) : Continuous fun f : WeakDual ℂ H =>
        inner ℂ (u i) (a - B p (weakRieszVec f)) := by
      simp_rw [inner_sub_right]
      exact continuous_const.sub (continuous_weakRieszVec_coord (B p) (u i))
    exact continuous_finsetSum _ (fun i _ => (hcoord i).norm.pow 2)
  by_contra hn
  have cover : K ⊆ ⋃ j, (F j)ᶜ := by
    intro f hf
    by_contra hout
    apply hn
    refine ⟨weakRieszVec f, ?_, fun p => ?_⟩
    · intro hz
      have he : δ ≤ ‖f e‖ := hf.2
      rw [← weakRieszVec_inner f e, hz] at he
      exact hδ.not_ge (by simpa using he)
    · have hj : f ∈ F p.natDegree := by
        by_contra hmiss
        exact hout (Set.mem_iUnion.mpr ⟨p.natDegree, hmiss⟩)
      simp only [F, Set.mem_iInter, Set.mem_setOf_eq] at hj
      have hsq := (hj p le_rfl).trans
        (Orthonormal.sum_inner_products_le (a - B p (weakRieszVec f)) hu)
      nlinarith [norm_nonneg (a - B p (weakRieszVec f))]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun j => (hF j).isOpen_compl) cover
  obtain ⟨y, hy, he, hall⟩ := h (s.sup id)
  let f := StrongDual.toWeakDual ((InnerProductSpace.toDual ℂ H) y)
  have hfy : weakRieszVec f = y := (InnerProductSpace.toDual ℂ H).symm_apply_apply y
  have hf : f ∈ K := by
    constructor
    · change dist ((InnerProductSpace.toDual ℂ H) y) 0 ≤ 1
      simpa using hy
    · change δ ≤ ‖f e‖
      rwa [← weakRieszVec_inner f e, hfy]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hf)
  obtain ⟨hjs, hbad⟩ := Set.mem_iUnion.mp hj
  apply hbad
  simpa only [F, Set.mem_iInter, Set.mem_setOf_eq, hfy] using
    hall j (Finset.le_sup (f := id) hjs)

theorem adjoint_polynomial_gap_gives_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (a y : H) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c)
    (hg : ∀ p : Polynomial ℂ, c ≤ ‖a - (Polynomial.aeval (ContinuousLinearMap.adjoint T) p) y‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let A := ContinuousLinearMap.adjoint T
  let v (p : Polynomial ℂ) : H := (Polynomial.aeval A p) y
  let S : Submodule ℂ H :=
    { carrier := Set.range v
      zero_mem' := ⟨0, by simp [v]⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by simp [v]⟩
      smul_mem' := by
        rintro z _ ⟨p, rfl⟩
        exact ⟨z • p, by simp [v]⟩ }
  have hS : (S : Set H) ⊆ {w : H | c ≤ ‖a - w‖} := by
    rintro _ ⟨p, rfl⟩
    exact hg p
  have hcl := closure_minimal hS
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hyS : y ∈ S := ⟨1, by simp [v]⟩
  refine ⟨Sᗮ, S.isClosed_orthogonal, ?_, ?_, ?_⟩
  · intro hb
    have ht : S.topologicalClosure = ⊤ := by
      rw [← S.orthogonal_orthogonal_eq_closure, hb]
      simp
    have ha : a ∈ S.topologicalClosure := by simp [ht]
    have hca : c ≤ ‖a - a‖ := hcl ha
    exact hc.not_ge (by simpa using hca)
  · intro ht
    have hyo : y ∈ Sᗮ := by simp [ht]
    exact hy (by simpa using (S.mem_orthogonal y).mp hyo y hyS)
  · intro x hx
    apply (S.mem_orthogonal _).mpr
    rintro _ ⟨p, rfl⟩
    have hA : A (v p) ∈ S := ⟨Polynomial.X * p, by simp [v]⟩
    exact (ContinuousLinearMap.adjoint_inner_left T x (v p)) ▸
      (S.mem_orthogonal x).mp hx (A (v p)) hA

theorem finite_space_projection_lower_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {r : ℝ} (hr : r < 1) :
    ∃ n : ℕ, ∀ x ∈ V, r * ‖x‖ ≤ ‖Q n x‖ := by
  classical
  let U (n : ℕ) : Set V := {v | r < ‖Q n (v : H)‖}
  have hopen (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (((Q n).continuous.comp continuous_subtype_val).norm)
  have cover : Metric.sphere (0 : V) 1 ⊆ ⋃ n, U n := by
    intro v hv
    have hv1 : ‖(v : H)‖ = 1 := by
      calc
        ‖(v : H)‖ = ‖v‖ := by rfl
        _ = 1 := by
          change dist v 0 = 1 at hv
          simpa only [dist_zero_right] using hv
    have hrv : r < ‖(v : H)‖ := by rwa [hv1]
    have he : ∀ᶠ n in atTop, r < ‖Q n (v : H)‖ :=
      ((hlim (v : H)).norm).eventually (lt_mem_nhds hrv)
    obtain ⟨n, hn⟩ := he.exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U hopen cover
  refine ⟨s.sup id, fun x hx => ?_⟩
  by_cases hz : x = 0
  · simp [hz]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hz
  let t : ℂ := ↑(‖x‖⁻¹)
  have ht : ‖t‖ = ‖x‖⁻¹ := by simp [t, Complex.norm_real]
  let v : V := t • (⟨x, hx⟩ : V)
  have hv : v ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [v, norm_smul, ht, hpos.ne']
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hv)
  obtain ⟨his, hvi⟩ := Set.mem_iUnion.mp hi
  have hlt : r < ‖Q i (v : H)‖ := hvi
  have hle := hlt.le.trans (hmono (v : H) (Finset.le_sup (f := id) his))
  change r ≤ ‖Q (s.sup id) (t • x)‖ at hle
  rw [map_smul, norm_smul, ht, ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ hpos).mp hle

theorem finite_columns_projected_gap
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    {n : ℕ} (a : H) (v : Fin n → H) {d r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hgap : ∀ z : Fin n → ℂ, d ≤ ‖a - ∑ i, z i • v i‖) :
    ∃ m : ℕ, ∀ z : Fin n → ℂ, r * d ≤ ‖Q m a - ∑ i, z i • Q m (v i)‖ := by
  classical
  let V := Submodule.span ℂ (insert a (Set.range v))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range v).insert a)
  have ha : a ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hv (i : Fin n) : v i ∈ V :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨m, hm⟩ := finite_space_projection_lower_bound Q hlim hmono V hr
  refine ⟨m, fun z => ?_⟩
  calc
    r * d ≤ r * ‖a - ∑ i, z i • v i‖ := mul_le_mul_of_nonneg_left (hgap z) hr₀
    _ ≤ ‖Q m (a - ∑ i, z i • v i)‖ :=
      hm _ (V.sub_mem ha (V.sum_mem fun i _ => V.smul_mem _ (hv i)))
    _ = _ := by simp

theorem projected_schedule_of_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (Q : ℕ → H →L[ℂ] H)
    (hlim : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hmono : ∀ x : H, Monotone fun n => ‖Q n x‖)
    (M : Submodule ℂ H) (hclosed : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, T x ∈ M) (a e : H) (ha : a ∉ Mᗮ) (he : e ∉ M) :
    ∃ (y : H) (c δ : ℝ) (m : ℕ → ℕ),
      ‖y‖ ≤ 1 ∧ 0 < δ ∧ δ ≤ ‖inner ℂ y e‖ ∧ 0 < c ∧
      ∀ (j : ℕ) (z : Fin (j + 1) → ℂ),
        c ≤ ‖Q (m j) a - ∑ k, z k • Q (m j)
          (((ContinuousLinearMap.adjoint T) ^ (k : ℕ)) y)‖ := by
  classical
  have he' : e ∉ (Mᗮ)ᗮ := by
    rw [M.orthogonal_orthogonal_eq_closure]
    change e ∉ closure (M : Set H)
    rwa [hclosed.closure_eq]
  rw [M.mem_orthogonal a] at ha
  rw [(Mᗮ).mem_orthogonal e] at he'
  push_neg at ha he'
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨v, hv, hve⟩ := he'
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simpa using hve)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simpa using hxa)
  let t : ℂ := ↑(‖v‖⁻¹)
  have ht : ‖t‖ = ‖v‖⁻¹ := by simp [t, Complex.norm_real]
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht ▸ inv_pos.mpr hvpos)
  let y := t • v
  have hy : y ∈ Mᗮ := (Mᗮ).smul_mem t hv
  have hunit : ‖y‖ ≤ 1 := by simp [y, norm_smul, ht, hvpos.ne']
  have hpin : inner ℂ y e ≠ 0 := by
    change inner ℂ (t • v) e ≠ 0
    rw [inner_smul_left]
    exact mul_ne_zero (by simpa using ht0) hve
  let A := ContinuousLinearMap.adjoint T
  have hA (w : H) (hw : w ∈ Mᗮ) : A w ∈ Mᗮ := by
    apply (M.mem_orthogonal _).mpr
    intro u hu
    exact (ContinuousLinearMap.adjoint_inner_right T u w).trans
      ((M.mem_orthogonal w).mp hw (T u) (hinv u hu))
  have hpow (k : ℕ) : (A ^ k) y ∈ Mᗮ := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hA _ ih
  let d := ‖inner ℂ x a‖ / ‖x‖
  have hd : 0 < d := div_pos (norm_pos_iff.mpr hxa) hxpos
  have hg (j : ℕ) (z : Fin (j + 1) → ℂ) :
      d ≤ ‖a - ∑ k, z k • (A ^ (k : ℕ)) y‖ := by
    let w := ∑ k, z k • (A ^ (k : ℕ)) y
    have hw : w ∈ Mᗮ := (Mᗮ).sum_mem fun k _ => (Mᗮ).smul_mem _ (hpow k)
    have hz := (M.mem_orthogonal w).mp hw x hx
    change ‖inner ℂ x a‖ / ‖x‖ ≤ ‖a - w‖
    apply (div_le_iff₀ hxpos).mpr
    calc
      ‖inner ℂ x a‖ = ‖inner ℂ x (a - w)‖ := by rw [inner_sub_right, hz, sub_zero]
      _ ≤ ‖x‖ * ‖a - w‖ := by exact norm_inner_le_norm x (a - w)
      _ = ‖a - w‖ * ‖x‖ := mul_comm _ _
  have hf (j : ℕ) := finite_columns_projected_gap Q hlim hmono a
    (fun k : Fin (j+1) => (A ^ (k : ℕ)) y)
    (r := (1/2 : ℝ)) (by norm_num) (by norm_num) (hg j)
  choose m hm using hf
  exact ⟨y, (1/2) * d, ‖inner ℂ y e‖, m, hunit, norm_pos_iff.mpr hpin,
    le_rfl, mul_pos (by norm_num) hd, hm⟩
```
