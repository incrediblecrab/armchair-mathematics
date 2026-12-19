REPORT:

**No counterexample.** For every \(t\ge1\), the shortened \(\mathrm{RM}(t,2t+2)\) coset graph has two vertices in the same layer with different inward-neighbor counts. This rules out the entire family by the paper’s definition of distance-regularity.

**Exact certificate.** Put \(Q=2^t\), \(r=2Q\), and \(V=\mathbb F_2^{2t+2}\). Index coordinates by \(V\setminus\{0\}\) and join code cosets differing by a coordinate unit. Take \(U=\langle e_1,\ldots,e_{t+1}\rangle\) and \(y=e_{t+2}\). Relative to the zero coset, the indicators of
\[
A=(U\setminus\{0\})\cup\{y\},\qquad B=y+U
\]
both have distance \(r\), but their inward-neighbor counts are **\(r\)** and **\(r(r-1)\)**, respectively. Exhaustive codeword enumeration gave \(4\) versus \(12\) at layer \(4\) for \(t=1\), and \(8\) versus \(56\) at layer \(8\) for \(t=2\).

The general count follows because the shortened code has minimum weight \(2r\), with minimum supports precisely the codimension-\(t\) affine flats avoiding zero. Thus a second minimum representative of either coset must be its complement in such a flat. No such flat contains \(A\): its affine span contains zero. For \(B\), the minimum representatives are exactly the \(r-1\) nonzero cosets of \(U\) in \(V\). Their supports are disjoint, and a coordinate gives an inward neighbor exactly when it belongs to a minimum representative.

The spectral computation independently detects the failure already at distance \(3\). For the triples \(\{e_1,e_2,e_1+e_2\}\) and \(\{e_1,e_2,e_3\}\), the normalized \(\theta_1\)-projector entries were \((-3/35,1/7)\) at \(t=1\) and \((35/93,637/1395)\) at \(t=2\). Averaging the minimum-weight dual characters gives the second entry minus the first as
\[
\frac{4Q(2Q-1)}{(Q+1)(2Q+1)(2Q^2-1)}>0.
\]
Equation (6) would require equality.

Finally, the all-ones coset distance is \(D_*=4Q-1\), not an established diameter. Substituting it into the conditional endpoint test gives \(\mu=2-3/(2Q+1)\) and \(D_*(\mu-2)\to-6\). With \(L=(2Q+1)(2Q^2-1)\), the exact margins are
\[
M_0=-\frac{4(2Q-1)(16Q^2-9Q-4)}{L},\qquad
M_1=-\frac{4(22Q^3-36Q^2+17Q-2)}{L}.
\]
Both are negative for every \(Q\ge2\), tending to \(-32\) and \(-22\). Thus even the conditional comparison favors both endpoints over \(D_*-2\); the endpoint conjecture itself remains unresolved.
