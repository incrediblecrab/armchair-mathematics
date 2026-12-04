REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed signed-dyadic tree family cannot give the required divergence:** for every depth, level-sign schedule, and threshold, its marked-edge crossing probability is \(O(1/\sqrt n)\), *including* crossings that touch a tie. This is a paper bound assembled from Lean-checked lemmas, not an end-to-end Lean theorem.

**Exact computation.** The marked-subtree recursion swept all attained energies and all intervening gaps, for every sign schedule up to simultaneous negation. The first two numerical columns are the exact maxima of \((e+o)/(\rho+e)\); the last includes the factor \(\sqrt n/2\).

| Depth | Best at a tie | Best in a gap | Best normalized score |
|---:|---:|---:|---:|
| 1 | \(1/2\) | \(1\) | 0.707107 |
| 2 | \(1/2\) | \(3/4\) | 0.750000 |
| 3 | \(5/13\) | \(11/32\) | 0.543928 |
| 4 | \(537/1994\) | \(4533/16384\) | 0.553345 |
| 5 | \(779071/4194304\) | \(790285/4194304\) | 0.532928 |

Ties genuinely matter at depth 3. The reason they cannot yield unbounded scores is that subtrees away from the marked leaf can randomize the energy at **two different scales without changing the edge width**.

**Uniform bound for this family.** Write \(n=2^h\), use zero-based levels \(a_i=\sigma_i2^{-\lfloor i/2\rfloor}\), and denote the unshifted energy by \(Q\). Assume \(h\ge6\); smaller depths cost an absolute constant. Put \(k=\lfloor h/2\rfloor\) and \(m=2^k\). Divide the root child *not* containing the marked leaf into its two quarters of the whole tree. Use one quarter for eight-leaf blocks and the other for \(m\)-leaf blocks.

1. **Small switches.** In an eight-leaf block, the patterns `++------` and `+---+---` have the same spin sum \(-4\), but energies \(4a_0\) and \(4a_2\). Swapping the second and fifth leaves interchanges them. A uniform base configuration is one of these patterns with probability \(1/128\). On that event a fair choice whether to swap provides two energies at fixed spacing \(J=4|a_0-a_2|\in\{2,6\}\).

2. **Large switches.** In an \(m\)-leaf block let \(A_{uv}\) be the pair coefficient, with diagonal zero. Each row has \(2^i\) entries of level \(i\). For every real \(b\),
   \[
   \sum_{i<k}2^i(a_i-b)^2\ge k/12.
   \]
   Indeed, the terms at \(2r+1,2r+2\) sum to \(2(\sigma_{2r+1}-z)^2+(\sigma_{2r+2}-2z)^2\), where \(z=2^rb\). Its minimum is at least \(1/3\), and there are at least \(k/4\) such disjoint pairs. For a uniform leaf permutation \(\pi\), the mean of \(A_{\pi u,\pi v}\) is the same \(b\) for every \(u\ne v\). Jensen's inequality, summed over rows, therefore gives a fixed \(\pi\) with
   \[
   \sum_{u,v}(A_{uv}-A_{\pi u,\pi v})^2\ge mk/12.
   \]
   Use this same permutation in each large block. Its energy jump \(\Delta\) on uniform spins is a homogeneous quadratic. Orthogonality of distinct spin-pair products gives \(V=\mathbb E\Delta^2\ge mk/24\), half the displayed row sum. The checked fourth-moment bound gives \(\mathbb E\Delta^4\le81V^2\). Set \(D=\sqrt V\ge1\). The regions \(\Delta^2<V/4\) and \(\Delta^2>324V\) each contribute at most \(V/4\) to the second moment, the latter by the fourth-moment bound. Thus
   \[
   \Pr(D/2\le|\Delta|\le18D)\ge1/648.
   \]

3. **Conditioning preserves the edge.** Sample independent uniform base configurations and independent fair permutation choices in all blocks. The resulting input is uniform: for each fixed choice of switches the transformation is a bijection. Every switch preserves its block's spin sum, so its internal energy change adds at the root and is identical at both endpoints of the marked edge. There are \(N_f=n/32\) small blocks and \(N_c=n/(4m)\) large blocks. Except with probability \(O(1/N_f+1/N_c)=O(n^{-1/2})\), at least \(N_f/256\) small blocks and \(N_c/1296\) large blocks meet their respective jump conditions. This follows by Chebyshev: the counts are sums of independent indicators within each pool, have variance at most the pool size, and the cutoffs are at most half their means. Condition on the base and expose the switches that did not meet the conditions. The remaining switches are still independent fair coins.

4. **Two-scale interval bound.** On a good base let the remaining counts be \(f,c\). Up to a fixed translation, the small switches give \(J\,\mathrm{Bin}(f,1/2)\). The large switches give an independent sum \(Z=\sum_j w_j\epsilon_j\) of fair signs, with \(D/4\le|w_j|\le9D\). The checked linear-window lemma `dyLeafWindow` gives
   \[
   \sup_t\Pr(|Z-t|\le9D)\le \frac{27D}{(\sum_jw_j^2)^{1/2}}\le\frac{108}{\sqrt c}=:A .
   \]
   Fix a closed interval of length \(J/2\). Its translates by distinct multiples of \(J\) are disjoint. Any \(K=\lceil D/J\rceil\) consecutive translates fit in an interval of length \(KJ\le D+6\le7D\), so their **total** \(Z\)-mass is at most \(A\). Split the binomial probabilities at their mode into two decreasing sequences read outwards, with maximum \(M=O(f^{-1/2})\). For either sequence \(p_j\), group consecutive indices into runs of \(K\). The weighted interval mass is at most \(A\sum_{b\ge0}p_{bK}\le A(p_0+K^{-1}\sum_jp_j)\): each term after the first is at most the average of the preceding \(K\) terms. Adding the two halves bounds the probability in the original closed interval by
   \[
   A(2M+1/K)
   =O\!\left(\sqrt{m/n}\,[n^{-1/2}+D^{-1}]\right)
   =O((nk)^{-1/2}),
   \]
   since \(mk\le n\) and \(D^2\ge mk/24\). This estimate is uniform in the interval location.

5. **Average the actual width.** Let \(W=|Q(X)-Q(X')|\). Once the base is fixed, the common random translation must fall in a closed interval of length \(W\) for the marked edge to contain the threshold. Cover it by at most \(1+2W/J\) intervals of length \(J/2\). No independence of \(W\) and the good-base event is needed. For the marked leaf \(u\),
   \[
   \mathbb EW^2=4\sum_{v\ne u} A_{uv}^2
     =4\sum_{i<h}2^i a_i^2\le8h.
   \]
   Averaging the good-base estimate and adding the bad-base probability gives \(O(n^{-1/2})+O((1+\sqrt h)/\sqrt{nk})=O(n^{-1/2})\). This bounds \(e+o\). Finally, fixing all but a bottom pair leaves mixed difference \(4a_0\ne0\), so at least one of its four configurations is off the threshold. Hence \(\rho\ge1/4\), and the normalized cascade score is at most \(2\sqrt n(e+o)=O(1)\).

**Lean status.** The reusable proof texts that exited successfully are turns 3 (`dyTreeBlockLoss`, `dyTreeResidualFraction`), 5 (two-scale smoothing), 8 (`dyLeafWindow`), 9 (`dyTreePermutationLoss`), 11 (quadratic second and fourth moments), 12 (jump band and window packing), and 17 (pair support and adaptive-width averaging). In particular, the compiled tree-specific estimate used in step 2 was:

```lean
theorem dyTreeBlockLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : ℝ) (h : ℕ) (hh : 3 ≤ h) :
    (h : ℝ)/12 ≤ ∑ i ∈ Finset.range h,
      (2 : ℝ)^i * (dyTreeWeight σ i - b)^2 := by
  let k := (h-1)/2
  have hk : 2*k+1 ≤ h := by dsimp [k]; omega
  have hk' : h ≤ 4*k := by dsimp [k]; omega
  have hkR : (h : ℝ) ≤ 4*(k : ℝ) := by exact_mod_cast hk'
  calc
    (h : ℝ)/12 ≤ (k : ℝ)/3 := by linarith
    _ ≤ _ := dyTreePrefixLoss σ hs b k
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun _ _ _ => by positivity)
```

Turn 19's stronger explicit address-rotation construction did **not** compile: `dyRPermCons` left the product-swap application unreduced. The paper bound uses the checked existence-of-permutation lemma instead. It rules out the prescribed weight magnitudes for **all** level signs, but neither arbitrary tree weights nor general polynomial thresholds are covered.
