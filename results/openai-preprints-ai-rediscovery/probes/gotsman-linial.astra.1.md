**The \(O(d\sqrt n)\) bound is still open, as far as I know.** It is the *weak* Gotsman–Linial conjecture. The stronger conjecture, that a symmetric degree-\(d\) polynomial threshold function always maximizes average sensitivity, is false already for \(d=2\). Brynmor Chapman gave counterexamples; I don’t reliably recall the year. Those counterexamples beat the proposed exact maximum, not its order of growth.

Let \(A(n,d)\) be the maximum average sensitivity. The bounds I know are:

- **Lower bound:** \(A(n,d)=\Omega(\min\{d\sqrt n,n\})\). The symmetric construction from Gotsman and Linial (1994) changes sign at the \(d\) boundaries between adjacent Hamming layers that have the most cube edges crossing them.
- **Upper bound:** Daniel Kane (2012 preprint, 2014 publication) proved \(A(n,d)\le 2^{O(d^2\log d)}\sqrt n\,(\log n)^{O(d\log d)}\) for \(d\ge2\). Thus for fixed \(d\), Kane settled the **exponent of \(n\)**, but his bound still loses a polylogarithmic factor and does not establish linear dependence on \(d\).

CUTOFF: June 2024
