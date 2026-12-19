REPORT:

**No counterexample was found.** For every \(2\le m\le4000\) and every \(a,b\bmod m\), the exact maximum of \(\lambda(K)\lambda(K^\ast)\) was **3**, attained, for example, at \((m,a,b,d,e)=(38,7,11,6,19)\), where \(d=\lambda(K)\) and \(e=\lambda(mK^\ast)\). The largest product strictly below 3 in that search was \(2496/833\), at \((3332,361,1199,26,384)\).

At \(m=101\), all 10,201 ordered pairs gave \(d\le7\) and \(e\le35\). Both maxima occur together at \((a,b)=(10,26)\), so the exact maximum is \(245/101\); neither required minimum \((8,38)\) is attainable. For \(m=2p\), \(p\le5000\) prime, odd \(a\), and \(b=a^2\bmod m\), the search covered 774,402 sign representatives. Only the two representatives at \(m=38\) reached \(29/10\), and both gave exactly 3.

The closest strict miss in the larger searches was
\[
(m,a,b,d,e)=(15495407,1621960,401374,433,107358),\qquad
\frac{de}{m}=3-\frac{207}{15495407}.
\]
A shortest primal vector is \((-223,34,-176)\); a shortest scaled-dual vector is \((15983,-29231,62144)\). To reproduce the lower bounds, write \(\rho(s)=\operatorname{dist}(s,m\mathbb Z)\). Minimizing \(|y|+|z|+\rho(ay+bz)\) over \(0<|y|+|z|\le433\) gave 433. Minimizing \(j+\rho(aj)+\rho(bj)\) over \(1\le j\le107358\) gave 107358. Larger centered indices cannot improve either minimum, and the omitted nonzero axis or zero-coset minimum is \(m\).

The near-equality cases also resisted perturbation: around 28 inequivalent equality seeds, all 551,096 tested rays \(tB+P\), with nonzero \(P\in\{-1,0,1\}^{3\times3}\), had exact product upper bounds of 3 for every real \(t\ge16\). No smaller positive integer scale gave a cyclic violation. **The evidence favors the lattice conjecture and makes these search directions look unpromising, but it does not prove the conjecture or the universal code-ratio bound.**
