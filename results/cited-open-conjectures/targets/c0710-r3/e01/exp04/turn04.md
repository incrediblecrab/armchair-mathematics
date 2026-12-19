REPORT:
No counterexample was found. For every \(r=3,\ldots,11\) and every nonzero seed row \(w\), the progression contained **exactly two squares**, at indices \(0\) and \(cd=N-1\). These were full counts over all indices, not just counts of the designated CRT rows. Across all 4,079 progressions, no interior term was a square.

In increasing order of \(r\), the exact \((N,Q(N;24,1))\) pairs were
\[
(22,7),\ (76,14),\ (342,30),\ (1450,62),\ (5970,126),\
(24226,254),\ (97602,510),\ (391810,1022),\ (1570050,2046).
\]
The lift measurements also went against clustering: for seed \(w=1\), let \(T\) be the offset from \(x\) to the nearest forward lift among the designated rows other than the two endpoint rows. Then \(\lfloor\log_2(T/(y-x))\rfloor\) increased from \(31\) at \(r=3\) to \(29{,}592\) at \(r=11\).

**Reproducible certificate for \(r=4,w=1\):** Label the first 15 primes above 4096 by \(p_1,\ldots,p_{15}\) in increasing order. Let \(A\) be the product at even indices, \(D\) the product at odd indices, \(q=AD\), and \(x=(5D-15A)/2\). For \(N=76\), one has \(x^2\equiv640\) and \(q\equiv2579\pmod{6240}\). Enumerating square residues gives
\[
\{0\le n<76:(640+2579n)\bmod6240\in\{j^2\bmod6240:0\le j<6240\}\}=\{0,75\}.
\]
Both survivors are actual squares: the last term is \(((5D+15A)/2)^2\). Thus \(Q(76;q,x^2)=2\), versus \(Q(76;24,1)=14\).

The nearly orthogonal CRT family looks unpromising: the benchmark grew while the count stayed at the two forced endpoints. This does not rule out larger untested parameters or prove the conjecture.
