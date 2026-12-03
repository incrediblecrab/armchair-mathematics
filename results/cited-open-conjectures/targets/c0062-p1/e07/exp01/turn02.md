REPORT:
**No counterexample.** For \(\lambda=(10,5)\), all 18 dominated targets \(\mu\) with at most three parts have nonnegative normalized coefficients for **every** integer \(k\ge1\). This rules out the proposed sign change for the rectangle and its three-variable neighbors, but does not settle Conjecture 1.5.

For \(\mu=(5,5,5)\), the \(k=2\) expansion begins \(t^{10}+14t^{11}+104t^{12}\), reproducing the checkpoint. The exact numerator \(A=[P_{(5,5,5)}(t)]J_{(10,5)}(q,t)\) explains why the bottom coefficient stays positive: its lowest \(q\)-power is \(q^5\), and
\[
[q^5]A=1-t-t^2+t^4+t^5-t^6=(1-t)(1-t^2)(1-t^3).
\]
Thus for \(0\le r<k\), no higher \(q\)-power contributes, and
\[
[t^{5k+r}]C=[t^r]\frac{(1+t)(1+t+t^2)}{(1-t)^{12}}>0.
\]
In particular, \([t^{5k}]C=1\) for every \(k\). For \(1\le k\le30\), the rectangular support was gapless on \([5k,55k+15]\), with 23,730 positive coefficients. An interior checkpoint is \([t^{1605}]C=7{,}649{,}649{,}455{,}461\) at \(k=30\).

**All-\(k\) certificate.** Macdonald branching with the integral hook factor, followed by triangular Hall–Littlewood conversion, gave exactly the same 18 bivariate numerators as the independent extraction \([z^\mu]\Delta_t(z)J_{(10,5)}(z;q,t)\). For each numerator let \(M=\deg_t A_\mu\), which ranged from 20 to 30. Exact division by \((1-t)^{15}\) for \(1\le k\le M\) gave **292,410 positive coefficients**, with no gaps inside the supports and no negatives. Divisibility extends to all \(k\): each derivative of order \(r<15\) of \(A_\mu(t^k,t)\) at \(t=1\) is a polynomial in \(k\) of degree at most \(r\), vanishing at \(k=1,\ldots,15\).

For \(k>M\), writing \(d=hk+s\), \(0\le s<k\), reduces coefficient extraction to chamber polynomials of total degree at most 14. The forward-difference test covered \(0\le h\le55\), fixing each \(s<M\) and using \((s-M,k-1-s)\) as nonnegative coordinates for \(s\ge M\). It found **326,343 positive, 159,177 zero, and no negative Newton coefficients**. The rectangle alone contributed \((21{,}454,10{,}466,0)\), despite 395 negative terms in its raw numerator. These signs certify the unsampled \(k\), not just the finite grid.
