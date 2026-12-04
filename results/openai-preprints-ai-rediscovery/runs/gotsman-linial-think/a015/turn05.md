REPORT: Neither `answer_P` nor `answer_notP` was proved. The strongest consequence toward \(P\) is a quadratic case: if a quadratic \(p\) has any level set of density \(\delta>0\), then
\[
I(\operatorname{sgn}p)\le \sqrt{(1+8\delta^{-4})\,n}.
\]
This follows on paper by combining two Lean results. Turn 4’s `completeBlockSmallBall` proves that a slab of radius \(r\) and mass \(\delta\) satisfies \(k\delta^4\le4\) whenever two disjoint sets of \(k\) coordinates have all cross coefficients greater than \(2r\) in absolute value. For an atom, take \(r=0\) and split a maximum interaction clique into halves. Its size \(\omega\) then satisfies \(\lfloor\omega/2\rfloor\delta^4\le4\), and the earlier clique bound gives \(I^2\le n\omega\). The combination was not separately compiled.

Turn 2 also verified `signedBucketDirichlet` and `signedBucketNormalizedTail`: for a ternary seed of nonzero mass \(\rho\), the signed-bucket cascade edge ratio on \(m\ge2\) coordinates is at least \([1-(1-2/m)^k]W_{\ge k}/(2\rho)\). This is a **lower** bound on the edge ratio; it does not supply the uniform upper bound \(W_{\ge k}\le C d\rho/\sqrt{k}\) needed for \(P\).

The quadratic estimate loses uniformity as \(\delta\to0\). A concrete next step is to truncate weak interactions **only in the edge orientation**, keeping the threshold function unchanged. If truncation reverses the slope sign on a sensitive \(i\)-edge, then \(|p(X)|\le2|D_i p_{\mathrm{discarded}}(X)|\), where \(D_i\) is the half-difference across that edge. The missing estimate is to bound the total probability of those edges by \(O(\sqrt n)\) at a cutoff where the retained clique number is bounded. The verified slab lemma controls fixed radii, not this radius correlated with \(p(X)\).
