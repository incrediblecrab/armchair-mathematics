REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an exact all-sign transport value for antipodal demands on every odd-dimensional Euclidean binary cube. It tends to zero, but the cubes do not have a uniform doubling bound. More decisively, **any normalized family of demands sharing one midpoint in a \(b\)-doubling Hilbert set has \(M\ge 1/(6b^3)\)**. Thus changing the side lengths, weights, or occupied scales cannot make the common-midpoint construction prove `answer_notP`.

**Sparse graph and routing certificate.** Give each \(T=1\) test edge its source distance as length. To apply the sparse-test metric transfer without assuming the graph is connected, temporarily add all missing edges at length \(L>5\operatorname{diam}(S)/4\). The resulting shortest-path metric dominates \(d\) by the triangle inequality and equals \(d\) on test edges. The \(T=1\) upper transfer bounds it by \(5d/4\). No shortest path can therefore use an added edge. This proves
\[
d\le d_G\le 5d/4.
\]

For \(w_i\ge0\) with \(\sum_i w_i d(p_i,q_i)=1\), put \(b_\sigma=\sum_i\sigma_iw_i(\delta_{p_i}-\delta_{q_i})\). Finite minimum-cost-flow duality gives
\[
\begin{aligned}
M_G
&=\max_\sigma\min_{\partial F=b_\sigma}\sum_e \ell_e|F_e|\\
&=\max_{\operatorname{Lip}_{d_G}(g)\le1}\max_\sigma
       \sum_i\sigma_iw_i\bigl(g(p_i)-g(q_i)\bigr)\\
&=\max_{\operatorname{Lip}_{d_G}(g)\le1}\sum_iw_i|g(p_i)-g(q_i)|.
\end{aligned}
\]
The metric comparison gives \(M\le M_G\le5M/4\): a \(d\)-Lipschitz test is admissible for \(d_G\), and a \(d_G\)-Lipschitz test divided by \(5/4\) is admissible for \(d\). Turn 6 Lean-checked the certificate direction: feasible flows of cost at most \(B\) for **every** sign imply \(1\le kDB\) for every \((k,D)\) chart. In particular \(B<1/j^2\) excludes a \((j,j)\) chart.

The fixed-routing check gives a genuinely different bound. Orient the edges \(u_e\to v_e\), and let \(F_{ei}\) be any fixed unit flow for demand \(i\). Write \(U_e=(u_e-v_e)/\ell_e\) and \(V_i=(p_i-q_i)/d(p_i,q_i)\), omitting zero-length terms. Summation by parts gives \(\sum_e F_{ei}(u_e-v_e)=p_i-q_i\). Hence for \(A_{ei}=\ell_e F_{ei}w_i\),
\[
\sum_{e,i} A_{ei}\langle U_e,V_i\rangle=1.
\]
The real Grothendieck inequality bounds this by
\[
K_G\max_{\epsilon,\sigma}\left|\sum_{e,i}A_{ei}\epsilon_e\sigma_i\right|
=K_G\max_\sigma\sum_e\ell_e\left|\sum_iF_{ei}w_i\sigma_i\right|.
\]
Thus **every fixed linear superposition of unit routes** has worst cost at least \(1/K_G\). This does not lower-bound the maximum of the sign-dependent minima.

**Exact cube calculation (mathematical proof, not an end-to-end Lean theorem).** Let \(n\) be odd, \(X=\{0,1\}^n\), \(H\) the Hamming distance, and \(d=\sqrt H\). Give each of the \(2^{n-1}\) antipodal pairs weight \(1/(2^{n-1}\sqrt n)\). Then
\[
\boxed{\displaystyle
M=\frac{1}{2^{n-1}\sqrt n}
  \sum_{k=0}^{(n-1)/2}\binom nk\sqrt{n-2k}.}
\]

For the upper bound, take any \(1\)-Lipschitz \(g\) for \(d\), and sort its values increasingly in the cube’s simplicial order, obtaining \(g^\uparrow\). Here is the use of Harper’s vertex-isoperimetric theorem: the integer-radius Hamming neighborhood of an initial segment is initial and has the smallest cardinality among neighborhoods of sets of that size. If \(x\) precedes \(y\), put \(h=H(x,y)\) and let \(A\) consist of the \(\operatorname{rank}(x)\) vertices with smallest \(g\), using one-based ranks. The \(h\)-neighborhood of the prefix through \(x\) contains \(y\), hence has at least \(\operatorname{rank}(y)\) vertices. So does the \(h\)-neighborhood of \(A\). On that neighborhood \(g\le g^\uparrow(x)+\sqrt h\), proving \(g^\uparrow(y)-g^\uparrow(x)\le\sqrt h\).

Choose a median \(c\). The unweighted sum of absolute differences on the antipodal matching is at most \(\sum_x|g(x)-c|=\sum_x|g^\uparrow(x)-c|\). For each \(k<n/2\), match the \(k\)-subsets to containing \((n-k)\)-subsets. Such a perfect matching exists by Hall’s theorem: the inclusion graph has the same positive degree \(\binom{n-k}{k}\) on both sides. Every matched pair crosses the median and has Hamming distance \(n-2k\). The sum of median deviations on that pair is therefore at most \(\sqrt{n-2k}\). Oddness matters: these matchings exhaust all vertices without leaving a middle layer. Summing proves the upper bound for **all** signs.

For equality, put \(T(x)=n-2|x|\) and \(g(x)=\operatorname{sgn}(T(x))\sqrt{|T(x)|}/2\). The scalar function \(\psi(t)=\operatorname{sgn}(t)\sqrt{|t|}/2\) satisfies \(|\psi(t)-\psi(s)|^2\le |t-s|/2\): for opposite signs use \((\sqrt{|t|}+\sqrt{|s|})^2\le2(|t|+|s|)\), and for equal signs use \((\sqrt a-\sqrt b)^2\le|a-b|\). Since \(|T(x)-T(y)|\le2H(x,y)\), \(g\) is admissible. Its difference on an antipodal pair at levels \(k,n-k\) is exactly \(\sqrt{n-2k}\). Thus the majority sign pattern attains the transport maximum. The formula gives \((\sqrt3+3)/(4\sqrt3)\) and \((\sqrt5+5\sqrt3+10)/(16\sqrt5)\) for \(n=3,5\), respectively, agreeing with turn 1’s exhaustive numerical assignments. The proof does not rely on their floating-point comparisons.

For independent uniform signs \(\varepsilon_i\), the formula is \(M=\mathbb E\sqrt{|\sum_i\varepsilon_i|}/\sqrt n\). Since \(\mathbb E(\sum_i\varepsilon_i)^2=n\), \(M\le n^{-1/4}\). Consequently odd \(n>(5/4)^4j^8\) gives \(M_G<1/j^2\). This is only an instance-wise obstruction: an open cube ball of radius strictly between \(1\) and \(\sqrt2\) contains its center and \(n\) neighbors, while every half-radius ball is a singleton. Its doubling bound is at least \(n+1\).

**Why the common-midpoint route fails at fixed doubling bound.** This argument does not assume the pairs form a cube or have equal lengths. Suppose \(p_i=o+v_i,\ q_i=o-v_i\) in a \(b\)-doubling Hilbert subset \(S\); the common midpoint \(o\) need not belong to \(S\). Discard zero-length demands and put \(t_i=\|v_i\|\). Partition by shells \(r\le t_i<2r\) for dyadic \(r\). Measure demand mass by \(2w_i t_i\), of total one.

In each occupied shell, all \(p_i\) lie in the open \(4r\)-ball about any one of them. Three halvings cover them by at most \(b^3\) balls of radius \(r/2\). Retain the indices in a heaviest such ball: they carry at least \(1/b^3\) of the shell mass and satisfy \(\|p_i-p_j\|<r\). Keep the heavier parity of dyadic shell exponents. The retained mass is at least \(1/(2b^3)\).

Prescribe \(g(p_i)=t_i/3,\ g(q_i)=-t_i/3\) on retained pairs. These prescriptions are \(1\)-Lipschitz:

- For endpoints with the same sign, use the reverse triangle inequality for their distances from \(o\).
- For opposite signs within a shell, reflection about \(o\) and the triangle inequality give \(\|p_i-q_j\|\ge 2\max(t_i,t_j)-\|p_i-p_j\|>\max(t_i,t_j)\), more than the required \((t_i+t_j)/3\).
- Between retained shells, the larger radius \(t\) is at least twice the smaller \(s\). Any two such endpoints are at distance at least \(t-s\ge(t+s)/3\).

Extend to \(S\) by \(g(x)=\min_z(g(z)+d(x,z))\) over retained endpoints. Each retained pair contributes one third of its mass to the scalar objective. Thus
\[
M_G\ \ge\ M\ \ge\ \frac{1}{6b^3}.
\]
In particular even arbitrary reweighting of a centrally antipodal family cannot furnish the required vanishing certificates at fixed \(b\).

**Lean record.** The exact successful Lean sources are the `Problem.PrefixTransport` block in turn 3 and the `Problem.SignedRouting` block in turn 6, both with exit status 0. The first proves `node_divergence`, `avg_diff`, `flow_dual`, `all_sign_work`, `rad_second_moment`, and `balanced_dual`. Its final checked lemma was:

```lean
theorem balanced_dual (cs : List ℝ) (s g : List Bool → ℝ) (u : List Bool)
    (hs : ∀ z, |s z| ≤ 1) (hzero : avg s cs.length u = 0)
    (hg : edgeTests g cs u) :
    2 * avg (fun z => s z * g z) cs.length u ≤
      Real.sqrt ((cs.map (fun x => x^2)).sum) := by
  have H := flow_dual s g cs u hg
  rw [hzero, zero_mul, sub_zero] at H
  have W := all_sign_work cs s hs u 0
  rw [zero_mul, add_zero] at W
  have R := rad_second_moment cs 0
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at R
  exact (H.trans W).trans ((le_abs_self _).trans (by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt R))
```

Here the edge tests concern **weighted Hamming cost**, not its square root. Turn 6 separately proves `pairing`, `scalar_certificate`, `coordinate_bounds`, and `chart_barrier` for routes with actual source edge lengths. Turn 7 did **not** compile as a block: `enum A _` failed to infer `fun x => |g x - c|` in `half_match_bound`. Supplying that function explicitly was not rerun; Harper’s cube hypotheses were also not formalized. The exact odd-cube formula and the common-midpoint lower bound above are therefore mathematical results, not claimed Lean completions. The remaining gap on this line is a fixed-\(b\) family with **non-common-midpoint demands** and uniformly cheap routes for every sign.
