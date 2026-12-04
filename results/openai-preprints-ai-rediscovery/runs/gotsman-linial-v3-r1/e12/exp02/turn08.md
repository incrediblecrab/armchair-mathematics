REPORT:

Neither `answer_P` nor `answer_notP` is proved. Lean verified that a uniform bound on the ternary Walsh-tail statistic implies `P`. In the other direction, the finite construction below gives a paper proof that every ternary witness yields a degree-at-most-\(d\) PTF on \(2k\) bits with
\[
I(f)\ \ge\ (1-e^{-1})^2\,\frac{kW_k}{\rho}.
\]
Thus boundedness of \(\sqrt{k}W_k/(d\rho)\) is equivalent to `P`. What remains unknown is whether that statistic is bounded.

**Finite extraction.** Let \(g=\operatorname{sgn}_0(q)\), where the ternary sign is zero at zero, and let \(\rho=\mathbb E g^2>0\). Fix \(1\le k\le n\), put \(m=2k\), \(L=\lceil1/\rho\rceil\), and \(\beta=1-e^{-1}\). At each stage \(t\), independently choose a uniform bucket \(b_{ti}\in[m]\) and a fair sign \(\sigma_{ti}\) for each input coordinate \(i\). Read \(X_t(z)_i=\sigma_{ti}z_{b_{ti}}\). Also choose one independent fair output sign \(\tau_t\). Output the first nonzero \(\tau_t g(X_t(z))\), or \(+1\) if there is none.

Fix any edge \(z,z^{\oplus j}\). At one stage its readouts \(X,Y\) have \(X\) uniform and \(Y\) obtained by flipping the coordinates with \(b_{ti}=j\). The mask consists of independent flips of rate \(1/m\) and is independent of \(X\), since the signs make \(X\) uniform conditional on all buckets. Write
\[
e=\Pr[g(X)\ne0,\ g(Y)=0],\qquad o=\Pr[g(X)g(Y)=-1].
\]
The reverse exit also has probability \(e\), by exchangeability. Both values vanish with probability \(1-\rho-e\). If exactly one is active, its fair stage sign gives disagreement probability \(1/2\), independently of the remaining stages. If both are active, disagreement occurs exactly on opposition. Thus for \(\ell\) stages the disagreement probability satisfies
\[
J_0=0,\qquad J_{\ell+1}=e+o+(1-\rho-e)J_\ell,\qquad
J_L=\frac{e+o}{\rho+e}\bigl[1-(1-\rho-e)^L\bigr].
\]
The bracket is at least \(\beta\), since \(L(\rho+e)\ge1\). This recurrence and formula also hold conditional on a *fixed* flip mask used at every stage, with independent uniform translations at the stages and \(e,o\) computed for that mask.

The sharper estimate uses the independent bucket choices **at each stage**. Put \(r=1-1/k\). For Walsh characters, \(\mathbb E[\chi_S(X)\chi_T(Y)]\) vanishes for \(S\ne T\) by averaging over \(X\), and equals \(r^{|S|}\) for \(S=T\) by averaging the mask. Hence
\[
\rho-e-2o=\mathbb E[g(X)g(Y)]=\sum_S r^{|S|}\widehat g(S)^2\ge0.
\]
By Parseval and \(r^k\le e^{-1}\), this also gives \(e+2o\ge\beta W_k\). The nonnegative correlation is useful because
\[
2\rho(e+o)-(e+2o)(\rho+e)=e(\rho-e-2o)\ge0.
\]
Consequently \(J_L\ge\beta^2 W_k/(2\rho)\). This holds for every fixed edge, so the expected influence is \(mJ_L\ge\beta^2 kW_k/\rho\). Some deterministic choice attains at least that expectation.

That choice really is a PTF with the specified tie convention. Let \(\delta\) be the smallest nonzero \(|q(x)|\) on the cube, \(M=\max_x|q(x)|\), and \(a=\delta/(2M+\delta)\). Use the polynomial
\[
Q(z)=\sum_{t=0}^{L-1}a^t\tau_t q(X_t(z)).
\]
After the first nonzero term at stage \(t\), the absolute sum of all later terms is at most \(a^tMa/(1-a)=a^t\delta/2\), so they cannot change its sign. If every term vanishes, `thresholdSign` returns \(+1\). Substituting signed variables does not raise degree; reducing every exponent modulo two preserves values on the cube and makes \(Q\) multilinear. Thus its degree is at most \(\min(d,2k)\). Applying `P` with a nonnegative witness \(C\) would give
\[
\frac{\sqrt{k}W_k}{d\rho}\le\frac{\sqrt2\,C}{\beta^2}.
\]

**Lean-verified direction.** Turn 5 exited successfully with the complete proof texts of `wtEdge`, `wtInfluenceTails`, `wtFromTail`, `wtRemoveTies`, and `wtP_of_ternary`. The principal checked theorem was:

```lean
theorem wtP_of_ternary (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
      ∀ q : MvPolynomial (Fin n) ℝ, IsMultilinear q → q.totalDegree ≤ d →
        0 < wtMass (wtTernary q) →
        ∀ k : ℕ, 1 ≤ k → k ≤ n → wtTail (wtTernary q) k ≤
          K * (d : ℝ) * wtMass (wtTernary q) / Real.sqrt (k : ℝ)) : P := by
  refine ⟨2*K, ?_⟩
  intro n d hn hd hdn p hm hdeg
  obtain ⟨q,hqm,hqd,heq⟩ := wtRemoveTies p hm hdeg
  have hf (x : Cube n) : polynomialThreshold p x = 1 ∨ polynomialThreshold p x = -1 := by
    unfold polynomialThreshold thresholdSign
    split <;> simp
  have hsq (x : Cube n) : (polynomialThreshold p x)^2 = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have hrho : wtMass (polynomialThreshold p) = 1 := by
    simp [wtMass, hsq, Cube, Fintype.card_pi]
  have ht := h n d hn hd hdn q hqm hqd
  rw [heq, hrho] at ht
  have hb := wtFromTail (polynomialThreshold p) hf (K*(d : ℝ)) (by positivity)
    (by simpa only [mul_one] using ht (by norm_num))
  linarith only [hb]
```

The factor \(2\) comes from \(I(f)=\sum_{k=1}^n W_k(f)\) for Boolean signs and \(\sum_{k=1}^n k^{-1/2}\le2\sqrt n\). The tie-removal lemma shifts \(p\) upward without crossing any strictly negative cube value, so the ternary hypothesis applies with mass exactly one.

**Exact search result.** For a block of size \(b\), a Walsh set meeting it in \(s\) coordinates, and a layer with \(t\) minus signs, the signed layer count is \([z^t](1-z)^s(1+z)^{b-s}\): each selected coordinate contributes a minus sign when included among the \(t\). Multiplying these counts across blocks and summing against \(g\) gives the integer numerator \(2^n\widehat g(S)\). Squared numerators have multiplicity \(\prod_j\binom{b_j}{s_j}\).

For the logged five-bit quadratic on blocks of sizes \(2,3\), this gives the following numerator matrix, indexed by Walsh set sizes \(s_1=0,1,2\) and \(s_2=0,1,2,3\):
\[
\begin{pmatrix}
0&0&8&0\\
0&4&0&-4\\
-8&0&0&0
\end{pmatrix}.
\]
The level-2 energy is \(352/1024=11/32\); the level-4 energy is \(32/1024=1/32\); all other levels vanish. Their sum is \(\rho=3/8\). The maximum statistic is therefore \(1/\sqrt2\), at \(k=2\): this sparse candidate does no better on the tail test than degree-two parity. More generally, \(W_k\le\rho\) rules out divergence unless \(k/d^2\) is unbounded.

**Formalization boundary.** In Turn 7, `wtBucketInfluence`, `wtSpectrum`, `wtStability_nonneg`, `wtStability_one`, and `wtTail_noise` elaborated without errors. The block did not compile as a whole: `wtAnnealedCascade` failed because `← mul_div_assoc` rewrote the division by \(2\) on the left instead of exposing the denominator \(\rho+e\) on the right. The deterministic polynomial realization and the assembled extraction theorem above were not Lean-checked. The line gives an exact test for candidate families, but neither a divergent family nor a uniform estimate was established.
