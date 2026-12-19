REPORT:

**No counterexample exists in the proposed two-shared-bit construction for any \(k\ge1\).** Even with independently chosen partial levels in all eight sections, the exact maximum cardinality is
\[
2D^2,\qquad D=K(4k,2k)=\sum_{j=0}^{k}\binom{4k}{j}.
\]
It is attained by requiring at least \(3k\) ones on the \(4k-1\) private intersection coordinates plus the first shared bit, and at least \(3k\) zeros on the \(4k\) private union coordinates. The second shared bit is free. This rules out the hypothesis, not counterexamples outside this construction.

The integer search gave maxima \(50,\ 2{,}738,\ 178{,}802,\ 12{,}670{,}578\) for \(k=1,2,3,4\), and exactly \(2D^2\) at every further tested \(k=5,6,8,10,12,16,24\). For \(k=1\), an independent enumeration using literal set intersections found 91 and 804 feasible labelled tables on the two sides. Of their 73,164 pairs, five attained 50 and none exceeded it.

**Exact certificate for all \(k\ge2\).** For private dimension \(m\), put \(\Phi_m(i)=K(m,2k-i)\) for integers \(-2\le i\le2\), interpolating linearly. If a section has size \(x=\Phi_m(h)\), \(0\le h\le2\), its largest compatible partner sharing \(c=0\) or \(1\) trace bits satisfies
\[
2^m-H_m(x,2k-c-1)\ \le\ \Phi_m(2c-h).
\]
At integer \(h\) this is equality: the initial segment consists of complete hole levels, possibly followed by the sets of the next level containing coordinate 1. Its neighborhood has the same description with ranks increased by the radius. Between consecutive endpoints, the sets being added all have the same rank and the same status of coordinate 1. Double-counting inclusions on the other \(m-1\) coordinates shows that adding a fraction \(\lambda\) of that block reaches at least a fraction \(\lambda\) of the corresponding new shadow block. This proves the bound for **every** partial size, not just the sampled ones.

Order a table as (empty trace, smaller singleton, larger singleton, full trace). The self-tests, nesting, and the displayed partner bound give a coordinatewise upper bound
\[
V_m(l,f)=\bigl(\Phi_m(-f),\Phi_m(-l),\Phi_m(l),\Phi_m(f)\bigr),
\qquad 0\le l\le1,\quad l\le f\le2-l.
\]
Here \(l,f\) are the larger-singleton and full-trace heights. A full section below \(\Phi_m(0)\) is dominated by the constant table; otherwise a larger singleton below \(\Phi_m(0)\) can be raised to that baseline since it is compatible even with a full section of size \(\Phi_m(2)\).

Splitting this region at \(f=1\) gives two triangles on each of which \(V_m\) is affine. Thus only four vertices per side need checking:
\[
(l,f)=(0,0),(0,1),(0,2),(1,1).
\]
For sorted tables the best relative labelling gives the score \(x_0y_3+x_1y_1+x_2y_2+x_3y_0\).

To reproduce the 16 corner checks, set \(C=\binom{4k}{k}\), \(R=D/C\), \(P=R/2-3/8\), and \(W=3k/[4(4k-1)]\). The five values \(\Phi_m(-2),\ldots,\Phi_m(2)\), divided by \(C\), are
\[
\begin{array}{c|ccccc}
m=4k-1&P-W&P&P+W&P+3/4&P+3/2-W\\
m=4k&R-1&R-3/4&R&R+3/4&R+3k/(k+1).
\end{array}
\]
For each corner pair I expanded \(64(k+1)(4k-1)(2R^2-\mathrm{score}/C^2)\). Three gaps vanish identically. The other 13 are affine in \(R\). In powers \(1,z,z^2\) of \(z=k-2\), their componentwise coefficient minima are \((408,320,32)\) at \(R=1\) and \((504,288,0)\) at \(R=3/2\). Since successive backward binomial ratios are below \(1/3\), \(1\le R<3/2\). All 13 gaps are therefore positive throughout the required range. No partial-level table pair reaches the counterexample threshold \(2D^2+1\).
