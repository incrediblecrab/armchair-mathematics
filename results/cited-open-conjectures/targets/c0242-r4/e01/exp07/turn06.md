REPORT:
No counterexample was found. The four-stride hypothesis is **ruled out at \(n=65{,}534\)** for every admissible radius and stride quadruple. At \(n=268{,}435{,}454\), it is ruled out for every \(W\le65{,}536\). Across **all** permitted dimensions, it is ruled out for \(W\le62{,}919\).

The exact test was simultaneous vanishing of the zeroth and second centered alternating binomial moments; reflection cancels the odd moments. In the initial polynomial search, all 3,780 tested radius/stride choices had primitive gcd \(1\). The broader search used primes near the outermost selected weight: at \(n=65{,}534\), just 14 viable stride prefixes passed both moments modulo the first prime tested for their outer radius, and none survived refinement. At \(n=268{,}435{,}454\), none passed both first-prime tests in the stated width range.

The uniform width exclusion follows from an exact separation bound. Write \(t=2^{6u+2}\). For both moments to vanish, the interval \([2r+4,\,2r+2W-4]\) must contain a root of each of the fourth- and sixth-order Krawtchouk polynomials arising from the binomial differences. Exact polynomial sign checks separated their positive roots by more than \(12t/100\), forcing \(W>4+3t/50\). At \(u=3\), this already requires \(W\ge62{,}920\), since \(W\) is even; the bound then grows by a factor of 64 in its \(t\)-dependent term at each step.

This family looks unpromising, but larger widths at \(u\ge2\) remain open. The computation does not settle Conjecture 1.1.
