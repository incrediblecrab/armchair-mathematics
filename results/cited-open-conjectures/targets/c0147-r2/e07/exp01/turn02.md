REPORT:

**No counterexample exists for \(\mu=(5,3,2,1)\).** All 32 Schur coefficients allowed by dominance lie in \(\mathbb Z_{\ge0}[q]\) for every positive integer \(k\); the other coefficients vanish. This rules out the signed-layer overlap hypothesis for this shape, not for general \(\mu\).

At \(k=15\), all 31 lower Schur Gram residuals from (2.1) vanished exactly after clearing denominators (degree bound 1154). Since \(0\le i\le14\), the exponent \(i+15h\) uniquely decoded each \(b_{ih}=[q^it^hs_\lambda]J_\mu\). Across the 32 targets, there were 3,240 positive and 3,240 negative layer entries.

For \(2\le k\le14\), exact binomial convolution gave **68,172 positive coefficients, 3,380 zeros, and no negatives**, counting full degrees by reciprocity. Exactly 10 target polynomials vanished at \(k=2\), two at \(k=3\), one at \(k=4\), and none at \(5\le k\le14\). Every nonzero polynomial had contiguous support. For example, at \(\lambda=(3,3,2,2,1)\), \(k=2\), the support was \(2\) through \(43\), both endpoint coefficients were \(1\), and \([q^{22}]F_\lambda=234566\). At \(k=1\), only the diagonal coefficient survived.

For \(k\ge15\), reciprocity reduced the check to \(d=jk+r\), \(0\le j\le10\), \(0\le r<k\). The sum \(\sum_{i+kh\le d} b_{ih}\binom{d-i-kh+10}{10}\) has degree at most 10 in \(k-15\) for fixed \(r\le14\), and total degree at most 10 in \((r-15,k-r-1)\) for \(r\ge15\). **All 5,280 fixed-remainder tests and all 352 two-variable tests had nonnegative forward differences at the origin** through total order 10. Their Newton expansions therefore certify nonnegativity on the entire integer domains, with no fallback or unresolved case.
