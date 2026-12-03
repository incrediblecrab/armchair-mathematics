**The \(O(d\sqrt n)\) bound is open, as far as I know.** Even for \(d=2\), I don’t know of a proof of \(O(\sqrt n)\). What was disproved was the *exact extremal* conjecture, not the proposed order of growth.

Gotsman and Linial (1994) conjectured that a symmetric degree-\(d\) polynomial threshold function that changes sign across the \(d\) middle Hamming-layer boundaries maximizes average sensitivity. Their example gives a lower bound of \(\Omega(\min\{d\sqrt n,n\})\) for the maximum. Brynmor Chapman later found counterexamples to exact maximality already for \(d=2\); I don’t recall the precise year.

The best general upper bound I know is **Daniel Kane’s** (2013; journal version 2014):
\[
2^{O(d^2\log d)}\,\sqrt n\,(\log n)^{O(d\log d)} \qquad (d\ge 2).
\]
Thus Kane obtained the correct exponent of \(n\) for every fixed \(d\), but a polylogarithmic gap remains even at degree two, and the bound does not give the conjectured linear dependence on \(d\).

CUTOFF: June 2024
