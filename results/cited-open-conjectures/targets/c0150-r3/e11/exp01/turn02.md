REPORT:

**The stable principal specialization distinguishes every pair of nonisomorphic spiders, at every order.** No two spiders can therefore give a counterexample to Conjecture 2.11. The unrestricted conjecture remains open.

**Exact computation.** Write \(S_G=\operatorname{ps}(X_G)\). For \(3\le k\le37\) and \(1\le j<k\), I computed \(H_j=(1-q)^jS_{P_j}(q)\) in \(\mathbb Q[q]/(\Phi_k)\) by the path-cut recurrence. **None of the 665 values vanished.** A reproducible certificate uses the prime \(p=53429314570632001\): evaluating each reduced \(H_j\) at \(q=47^{(p-1)/k}\bmod p\), the product over all 665 cases is \(1509979696804182\bmod p\).

For every \(k\ge38\), take \(\zeta=e^{2\pi i/k}\) and \(d=|1-\zeta|<2\pi/k<1/6\). The recurrence coefficients satisfy \(a_1=1\) and \(|a_i|\le d^{i-1}\), since \(|1-\zeta^i|\ge d\) for \(1\le i<k\). Starting with \(H_1/H_0=1\), if all preceding ratios have modulus greater than \(1/2\), then
\[
\left|\frac{H_j}{H_{j-1}}-1\right|
\le\sum_{i=2}^{j}|a_i|\left|\frac{H_{j-i}}{H_{j-1}}\right|
\le\sum_{h\ge1}(2d)^h<\tfrac12.
\]
Thus the induction continues through \(j=k-1\), proving the required nonvanishing at every remaining order.

**Why this separates spiders.** Edge inclusion–exclusion recovers the vertex count \(n\) as the pole order at \(q=1\). At a primitive \((n-1)\)st root \(\xi\), it gives
\[
[(1-q^{n-1})S_T]_{q=\xi}=(-1)^{n-2}\frac{\#\text{leaves of }T}{1-\xi},
\]
because a connected set of \(n-1\) vertices omits exactly one leaf.

Now compare spiders of equal order and leaf count. Let \(r\) be the first arm length with different multiplicity, \(s=r+1\), and \(k=n-s\). After removing the common arms shorter than \(r\), the remaining arms have the same count \(t\ge2\) and total length at least \(tr+2\): excess zero or one would force identical multisets. Hence \(k>s\). Every arm is shorter than \(k\), since outside a longest arm there are another arm of length at least \(r\) and a third of length at least one.

At a primitive \(k\)th root \(\zeta\), only edge subsets with a \(k\)-vertex component contribute to \((1-q^k)S_T\). That component is unique and contains the hub. Its complement consists of terminal paths totaling \(s\) vertices. Trims of at most \(r\) vertices per arm cancel between the spiders because their arm lengths truncated at \(r\) have identical multisets. The only remaining trim removes \(s\) vertices from one arm. Therefore
\[
[(1-q^k)(S_T-S_{T'})]_{q=\zeta}
=(-1)^{k-1}\bigl(N_{\ge s}(T)-N_{\ge s}(T')\bigr)S_{P_s}(\zeta).
\]
The arm-count difference is the negative of the multiplicity difference at \(r\), and the path factor is nonzero by the computation and induction above. This gives an exact distinguishing certificate for every such pair.
