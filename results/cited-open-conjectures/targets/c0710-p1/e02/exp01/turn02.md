REPORT:

No counterexample. For every step \(1\le q\le8192\), every primitive square residue, and every hit count \(k\ge5\), the index span of \(k\) consecutive positive square hits was at least \(H(k)\). A strict win requires a span **less than** \(H(k)\), because an \(H(k)\)-term progression ends at index \(H(k)-1\).

The sweep covered 5,520,773 residue groups and 20,401,610 starting roots. Later starts in the same root class only increase the span. Splitting \(k\) modulo \(\operatorname{lcm}(R,2)\), where \(R\) is the group size, gave 108,461,908 quadratics, minimized exactly over all nonnegative integer block numbers. None had a negative minimum. All 107,981,400 quadratics for residues other than \(1\bmod q\) had strictly positive minima.

The closest non-\(1\) case was \(49+120n\) with \(k=8\). Its first eight square roots are \(7,13,17,23,37,43,47,53\), at indices \(0,1,2,4,11,15,18,23\). Its eighth hit therefore arrives at length **24**, one term later than the benchmark’s eighth hit at length **23**. This rules out the proposed short-cluster mechanism throughout the tested step range, not for larger steps.
