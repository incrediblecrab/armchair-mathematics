**The \(O(d\sqrt n)\) bound is still open, as far as I know from memory—even for \(d=2\).** What was disproved is the stronger 1994 conjecture of Gotsman and Linial: that a particular symmetric degree-\(d\) threshold function maximizes average sensitivity *exactly*. John Urschel and Victor Wang gave quadratic counterexamples; I don’t recall the exact year. Those examples do not disprove the proposed order of growth.

The best general upper bound I know is **Daniel Kane’s (2014)**: for \(d\ge 2\), the average sensitivity is at most
\[
2^{O(d^2\log d)}\sqrt n\,(\log n)^{O(d\log d)}.
\]
For the lower bound, a symmetric threshold function that changes sign across the \(d\) middle Hamming-layer boundaries achieves \(\Omega(\min\{d\sqrt n,n\})\). Thus for fixed \(d\ge 2\), Kane proved the correct **exponent** of \(n\), but a polylogarithmic gap remains. For \(d=1\), majority attains the maximum, which is \(\Theta(\sqrt n)\).

CUTOFF: June 2024
