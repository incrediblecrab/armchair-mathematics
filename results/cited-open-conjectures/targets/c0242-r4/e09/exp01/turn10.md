REPORT:

**No counterexample exists among profiles of period \(m\le96\) at any \(n>8192\).** The computation covers every Boolean mask, without assuming reflection symmetry or sparse support. This rules out the proposed periodic family; it does not prove Conjecture 1.1 for unrestricted profiles.

With \(N=n-3\) and \(S\) the cyclic shift, deficit at least four requires \((1-S)^N b\) to vanish at shifts \(0,1,2,3\). A cubic Fourier test isolated a leading coefficient by cancelling up to three competing frequencies. Rational bounds on the chord lengths, Parseval’s inequality, and the fact that a nonzero algebraic integer has absolute norm at least one gave certified cutoffs for **all 363 leading-frequency cases**. Only 13 periods required a finite search. The smallest was \(m=79\), through \(n=8542\); the largest cutoff was \(n=17101\), at \(m=93\).

The finite search excluded **all 38,538 remaining period/dimension pairs** using **2,116 pairs of modular-kernel certificates**. The four difference rows were folded modulo the period and tested modulo \(17^{126}\), or \(19^{126}\) for periods 85, 88, and 92. Splitting each word into its reflected sum and difference retained both components of every mask. For each kernel, exact integer arithmetic verified basis membership, full index, and a Gram–Schmidt lower bound on every nonzero vector’s length. At a base dimension \(n\), a hit at \(n+e\) would put \((1-S)^e b\) in that kernel; its oscillation is at most \(2^e\). The length bounds forced the reflected difference and the constant-subtracted reflected sum both to vanish, which forces the original mask to be constant.

Thus no tested mask qualifies, and there is no nonconstant profile with four zero moments to report.
