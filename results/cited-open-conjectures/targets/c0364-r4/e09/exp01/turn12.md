REPORT: No counterexample was found. The two exact tests establish the triangular law for every coefficient-three translate of one explicit seed by a positive-LR direction with at most nine rows. There is no bound on the generator multiplicities.

The seed in original row notation is
\[
b=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3)).
\]
Precisely, let \(g\) be a partition triple with at most nine rows and \(c(g)>0\), and add it to \(b\) componentwise. If \(c(b+g)=3\), then the **conjugated** triple \(B=(b+g)'\) satisfies
\[
c(MB)=\binom{M+2}{2}\qquad(M\ge1).
\]
Conjugation precedes stretching here; the computation does not assert the same polynomial for \(M(b+g)\).

The exact integer search exhausted the primitive directions preserving three: **41 types**, giving **43,470,336** compatible supports, including the empty support. There were **243 maximal supports**. On every one, local-quiver elimination gave eventual dimension **2**, and enumeration with the generator-tight inequalities gave exactly **3 base offsets and 6 doubled offsets**. Any smaller support with arbitrary multiplicities is bounded above by a sufficiently large maximal diagonal and below by the seed, by tableau addition at each scale. Thus its stretching polynomial has degree at most two and values \(1,3,6\) at \(M=0,1,2\), which force the displayed law.

The apparent dimension-three hits failed the premise. For example, take \(g'=((6,1),(5,2),(8,5,1))\). Exact LR enumeration gave \(c(g)=2\) and \(c(b+g)=4\), not three. The two-test method is promising as an exclusion criterion; this entire family is ruled out, but the general conjecture remains undecided.
