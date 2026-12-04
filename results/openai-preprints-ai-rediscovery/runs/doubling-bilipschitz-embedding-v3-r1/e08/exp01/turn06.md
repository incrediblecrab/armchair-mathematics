REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The bounded-rank approximation compiled, but converting it to a Euclidean distance matrix by reweighting its polynomial features cannot work uniformly.** This failure occurs even for one-dimensional charts with comparison constant arbitrarily close to \(1\), on metrics that themselves embed isometrically into the line.

**Verified Lean results.** Turn 2 compiled `Problem.SquaredChart.quartic_factorization` and `Problem.SquaredChart.chart_low_rank`. For an \(m\)-dimensional chart satisfying \(d(i,j)\le\|u_i-u_j\|^2\le Ld(i,j)\), the matrix constructed is exactly \(M_{ij}=\|u_i-u_j\|^4\). Here is the compiled rank certificate, with its helpers from turn 2:

```lean
theorem chart_low_rank {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (u : X → EuclideanSpace ℝ ι) (L : ℝ)
    (hu : ∀ i j, dist i j ≤ dist (u i) (u j)^2 ∧ dist (u i) (u j)^2 ≤ L * dist i j) :
    ∃ M : Matrix X X ℝ,
      M.rank ≤ (Fintype.card ι)^2 + 2 * Fintype.card ι + 3 ∧
      ∀ i j, dist i j ^ 2 ≤ M i j ∧ M i j ≤ (L * dist i j)^2 := by
  classical
  let A : Matrix X (Addr ι) ℝ := fun i => row (fun t => u i t)
  let B : Matrix (Addr ι) X ℝ := fun t j => col (fun s => u j s) t
  refine ⟨A * B, ?_, ?_⟩
  · calc
      (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
      _ ≤ Fintype.card (Addr ι) := Matrix.rank_le_card_width A
      _ = _ := by simp [Addr] <;> ring
  · intro i j
    have e : (A * B) i j = (dist (u i) (u j)^2)^2 := by
      rw [euclidean_sq]
      exact row_col _ _
    rw [e]
    exact ⟨pow_le_pow_left₀ dist_nonneg (hu i j).1 2,
      pow_le_pow_left₀ (sq_nonneg _) (hu i j).2 2⟩
```

The factorization also explains precisely when no repair is needed. Pin at a point \(o\). By `quartic_factorization`, the pinned Gram matrix is \(G=AA^\top-BB^\top\), where the rows of \(A,B\) are the pinned differences of the positive and negative features, respectively, and \(A\) has only \(m\) columns. If \(G\succeq0\), then for \(A^\top v=0\) we have \(0\le v^\top Gv=-\|B^\top v\|^2\). Thus \(B^\top v=0\) and \(Gv=0\), proving \(\operatorname{rank}G\le m\). A Gram factor of \(G\) then realizes the distances \(\|u_i-u_j\|^2\) in \(\mathbb R^m\), with distortion at most \(L\) for \(d\). But even \(u=0,1,2\) with \(d(i,j)=|i-j|\) gives \(L=2\) and pinned Gram determinant \(1\cdot16-8^2=-48\).

**Obstruction to repairing the features.** Turn 4 compiled `Problem.CubicRepair.chart_promise` and `Problem.CubicRepair.cubic_lower_bound`. On nine points indexed by \(j,e\in\{-1,0,1\}\), take chart coordinate \(u=j+se\) and original real coordinate \(h=(j+s^2e)/4\), where \(0<s\le1/8\). The chart has \(L=32\), yet every vector-valued cubic in \(u\) that embeds the original metric with distortion \(T\) satisfies \(sT\ge1\). Its coefficients may depend on the cloud, and the target may be any real normed space.

The following argument extends the obstruction to **every fixed polynomial degree and every prescribed \(L>1\)**. This generalization is mathematical, not Lean-checked; turn 5 checked five instances using exact rational arithmetic.

Fix degree \(r\ge2\), integers \(q\ge3,\ell\ge1\), and put \(N=q^\ell,\ s=1/N\). Use \(r\) nodes \(z_0=0,\ z_i=q^{i-1}\) for \(1\le i<r\). The \(2r\) chart and original coordinates are
\[
u_{i,e}=z_i+es,\qquad h_{i,e}=c(z_i^2+es^2),\qquad e\in\{0,1\}.
\]
Write \(\epsilon=1/(q-1)\), \(\eta=1/(q^2-1)\), and \(c=(1-\epsilon)^2/(1+\eta)\). In any nonzero chart difference, let \(\beta\) be its largest differing digit weight. The smaller weights sum to at most \(\epsilon\beta\) by the geometric series. In the corresponding original difference divided by \(c\), the leading weight is \(\beta^2\) and the smaller weights sum to at most \(\eta\beta^2\). Consequently
\[
|\Delta h|\le|\Delta u|^2\le L_q|\Delta h|,\qquad
L_q=\frac{(1+\epsilon)^2(1+\eta)}{(1-\epsilon)^2(1-\eta)}
\longrightarrow 1.
\]

For a vector polynomial \(F\) of degree at most \(r\), the difference quotient \(Q(t)=(F(t+s)-F(t))/s\) has degree at most \(r-1\). Let \(l_i\) be the Lagrange cardinal polynomials on the \(r\) nodes. Interpolating \(Q\), then averaging at \(t=0,s,\ldots,1-s\), gives the telescoping identity
\[
F(1)-F(0)=\sum_i w_i Q(z_i),\qquad
w_i=\frac1N\sum_{k=0}^{N-1} l_i(ks).
\]
The important bound is \(\sum_i|w_i|\le q/(q-2)\), **independent of both degree and scale**. Indeed, on \([0,1]\), \(l_0,l_1\ge0\). For \(i\ge2\), the factor of \(|l_i(t)|\) from node zero is at most \(1/z_i\); each other earlier-node factor is at most one since \(z_i\ge qz_j\). All later-node factors together are at most \((q-1)/(q-2)\), since their denominator product after normalization is at least \(1-\sum_{h\ge1}q^{-h}=(q-2)/(q-1)\), and their normalized numerators are at most one. Hence \(\sum_{i\ge2}|l_i(t)|\le1/(q-2)\), using \(\sum_{i\ge2}1/z_i\le1/(q-1)\). Because \(\sum_i l_i(t)=1\), the total absolute sum is at most \(1+2/(q-2)\). Averaging proves the bound on \(w\).

If \(F\) has stretches in \([a,Ta]\) for the original metric, each short chord gives \(\|Q(z_i)\|\le Ta c s\), whereas the long chord gives \(\|F(1)-F(0)\|\ge ac\). Substitution yields
\[
T\ \ge\ \frac{N(q-2)}q.
\]
Thus one can first choose \(q\) to meet the prescribed chart quality and then send \(\ell\) to infinity. For example, the exact computation with \(q=1024,\ r=24,\ \ell=4\) certified \(L_q<1.01\) and \(T\ge1{,}097{,}364{,}144{,}128\) on 48 points.

In particular, **discarding the negative eigenvalues of the pinned quartic Gram matrix is a dead end**. On a real chart each column of that matrix is a polynomial of degree at most three in the row coordinate \(u\): the fourth-degree terms in \((u-o)^4-(u-v)^4\) cancel. Every positive-eigenvalue eigenvector lies in the column space, so the resulting Euclidean coordinates are evaluations of cubics and obey the obstruction above. What remains unresolved is constructing a comparable low-rank positive semidefinite Gram matrix **outside** this feature space, or ruling out all such matrices. The examples do not do the latter: \(h\) itself is an isometry into \(\mathbb R\).
