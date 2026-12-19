REPORT:

**No six-cut profile with span \(W\le 200\) has deficit at least four, in any dimension.** The exact search exhausted all **225,901,760** gap patterns up to reversal permitted by the affine sign test. A six-cut counterexample would need both \(W\ge201\) and \(n<(W-1)^2\).

The four zero cut moments require the six values
\[
(-1)^{s_i}\left|\prod_{j\ne i}(s_i-s_j)\right|\binom{N}{A+s_i}
\]
to be affine in \(s_i\). Clearing adjacent binomial ratios gives five homogeneous equations for the intercept and slope, without dividing by binomial residues. In the final block \(197\le W\le200\), successive primes \(211,223,227,229,233\) reduced **22,132,320** patterns to **148,580**, **1,025**, **8**, **1**, then **0**.

Only one pattern in the entire search survived its assigned prime list: the span-176 offsets \((0,4,122,140,148,176)\). Modulo \(179\) and \(181\), respectively, the only possible residues for \((A,N-A)\) were \((118,61)\) and \((164,18)\). Their least nonnegative CRT representatives are \((28400,20109)\), forcing \(N\ge48509\). Exact interval bounds on the cleared moments, using 19 dyadic intervals covering \(0\le A/N\le1\), excluded every \(N\ge16384\). Thus even this modular survivor admits **no integer placement**.

The bound \(n<(W-1)^2\) applies also to **untested spans**. For \(n\ge(W-1)^2\), after reflection, the cubic test \(x(x+1)(x+2)\) makes the binomial-weighted values strictly increasing, giving a nonzero cut pairing for all-even gaps or an odd gap separating two odd-length blocks. For an odd gap separating two even-length blocks, a linear test makes the weighted values decrease on the first block and increase on the second, so their pairings have the same strict sign. The increment identities were checked symbolically and against 321,690 direct integer pairings.

The evidence favors the conjecture. It rules out the bounded-span six-cut hypothesis, not six cuts of arbitrary span or the conjecture’s failure for profiles with more cuts.
