REPORT:

**No counterexample: \(\nu_7(D_{21})=7=\lfloor 42/6\rfloor\).** Exact DVV computation, extracting connected integrals by formal logarithm, exhausted all 134,647 partitions of \(60\) with parts at least \(2\). Adding \(1\) to each part gives precisely the top-degree tuples with every exponent at least \(3\). For reduced-denominator exponents \(0,1,\ldots,7\), the respective counts were \(552,\ 1606,\ 5199,\ 17356,\ 33639,\ 38005,\ 30489,\ 7801\). None reached \(8\).

One of the 7,801 maximizers gives the exact lower certificate
\[
\left\langle\tau_3^7\tau_{47}\right\rangle_{21}
=\frac{4418012802473031180821050067}
       {120479517427809172526284573778110568202240000000}.
\]
The fraction is reduced, and its denominator divided by \(7^7\) is \(6\bmod 7\).

The minimum-mark reduction makes the search conclusive. If a tuple with the fewest marks exhibiting an excess contained \(\tau_2\), pivoting there in DVV would divide by \(15\), a \(7\)-adic unit. Every merge has fewer marks and hence no excess. The genus-drop term has denominator exponent at most \(\lfloor20/3\rfloor=6\) by Holmes’s bound. Genus-zero splits vanish, and every positive-genus split has exponent at most \(\lfloor h/3\rfloor+\lfloor(21-h)/3\rfloor\le7\). Thus a minimal excess would have appeared in the enumeration. This rules out \((g,p)=(21,7)\) as a counterexample without settling the general conjecture.
