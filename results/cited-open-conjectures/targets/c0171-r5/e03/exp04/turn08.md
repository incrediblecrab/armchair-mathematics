REPORT:

No counterexample was found. Any graph other than an even-order path with \(R<\mathrm{rad}\) must satisfy **all three** conditions
\[
n-2\mathrm{rad}\ge 41,\qquad \Delta\ge 24,\qquad m-n+1\ge 81.
\]
These exclusions have no subdivision-length cutoff. The evidence favors the statement but does not prove it.

At the requested starting slack \(h=3\), write \(F=n-2R\), so a violation requires \(F>3\). The spanning-tree leaf bound gives \(\Delta\le5\). For \(\Delta\le4\), the induced-path screen gave \(F\le29/10\). For \(\Delta=5\), **none of 190,747 star-attachment profiles survived**: the largest certified upper bound was \(152786405/10^8<3\). Thus every graph at this slack satisfies \(R-\mathrm{rad}=(3-F)/2\ge1/20\).

At larger slack, contracting a maximum-degree vertex and its neighbors lowers radius by at most one. Exact bounds on the change in \(R\), combined with the induced-path screen, excluded every \(h\le40\). For \(h\ge41\) and \(\Delta\le23\), the path-incidence computation certified
\[
F\le\frac{947343h+1903026}{10^6}<h.
\]

The fixed-rank screen excluded every cycle rank through 80. It used the fact that a smallest counterexample of a fixed positive rank must have \(t<2\sqrt{\Delta}\) leaves: deleting them preserves rank and lowers radius by at most one, while reattaching them raises \(R\) by at least \(t/(2\sqrt{\Delta})\). At rank cap 100, the first unresolved parameter box was \(\Delta=43,\ h\ge41,\ t\le13\). That is a limit of the screen, **not** a feasible graph or a negative-gap certificate.
