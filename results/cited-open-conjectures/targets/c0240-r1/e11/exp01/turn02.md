REPORT:
**The unrestricted maximum is exactly 1,024 for all 3,833 targeted affine classes.** These cover all 1,899,000 ten-point sets \(D\subseteq\mathbb Z/25\) having overlap at least six with a distinct translate. No class was unresolved. None gives a counterexample: the maximum density is \(1,024/2^{25}=2^{-15}=2^{-|B|}\).

For each representative, binary Gaussian elimination verified that the ten columns on every translate \(D+t\) have rank ten: 95,825 rank checks in total. This bounds **arbitrary** families. For distinct compatible omissions \(X,Y\), the definition puts \(X\cup Y\) inside one translate \(D+t\). The nonempty symmetric difference \(X\triangle Y\) therefore has nonzero column XOR. Thus \(X\mapsto\bigoplus_{i\in X}c_i\) is injective on the family, giving at most \(2^{10}\) omissions. All \(2^{10}\) subsets of \(D\) attain the bound, since their complements contain \(B\).

One reproducible certificate is \(D=\{0,1,2,5,6,7,10,11,13,14\}\), with columns \(c_0,\ldots,c_{24}\) encoded as ten-bit integers:
`[1, 2, 4, 361, 568, 8, 16, 32, 108, 557, 64, 128, 402, 256, 512, 231, 681, 347, 209, 533, 817, 63, 753, 655, 969]`.

The exact maximum did not change as the largest distinct-host overlap rose from 6 to 9 (3,187, 603, 42, and 1 classes respectively). This rules out the entire tested range as a source of counterexamples; it does not settle the general conjecture.
