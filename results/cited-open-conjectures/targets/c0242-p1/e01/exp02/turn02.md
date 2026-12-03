REPORT:

No counterexample: the five-weight construction is ruled out for every even \(8194\le n\le32768\). The prime bound excluded 4,640 sizes. At the remaining 7,648 sizes, **none of the 318,390 eligible odd offsets** gave an integer value for \(b^2\), let alone an even square.

For \(n=2s\), write \(C_j=\binom{2s}{s+j}\). Reflection cancels the first and third centered moments. Vanishing of the zeroth and second requires \(a\) odd, \(b\) even, and \(2C_a-C_0=2C_b>0\). Eliminating \(C_b\) gives
\[
b^2=\frac{2a^2C_a}{2C_a-C_0}.
\]
The exact division had nonzero remainder in every case. Since \(C_a\) decreases strictly with \(a\), stopping when the denominator became nonpositive omitted no possible solution. This extends the paper’s negative evidence through 32,768 for this family only; it does not settle Conjecture 1.1.
