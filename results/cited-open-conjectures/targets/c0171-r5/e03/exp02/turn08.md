REPORT:

**No counterexample.** The private-leaf mechanism is ruled out for nonperiodic chord fans with at most seven terminals in the tested model: the chords form a connected simple graph on the terminals, with at least four chords and at least three terminals incident to multiple chords. This exclusion allows arbitrary positive rim-segment lengths that keep the core simple.

After pruning cores with \(R(H)-r\ge1\), the finite search had **60 surviving profiles and 198 inclusion-minimal center covers**. Every vertex of every surviving core was a center. The smallest bare gap was \(-3/2+\sqrt2/2+\sqrt3\), so a violation required leaf cost \(L<5/2-\sqrt2/2-\sqrt3<0.061\). No cover even achieved \(L<1\). In the six surviving unbounded parity families, each cover required three distinct degree-two supports, forcing \(L\ge\sqrt3+\sqrt6-3>1\).

**Exact closest finite result.** Take the cycle \(0,1,2,3,4,5,0\), add chords \(02,03,13,14\), then attach leaves \(6,7,8\) to \(2,4,5\), respectively. All six old eccentricities were \(2\); the new eccentricities are \((3,3,3,3,3,3,4,4,4)\). The augmented edge degree products \(3,4,12,16\) have multiplicities \(1,2,2,8\), giving
\[
R-\mathrm{rad}
=\frac1{\sqrt3}+\frac2{\sqrt4}+\frac2{\sqrt{12}}+\frac8{\sqrt{16}}-3
=\frac2{\sqrt3}>0.
\]
Thus the leaves **did** raise the radius, but their exact cost was \(9/4-\sqrt6/6-\sqrt2/4-\sqrt3/6>1\).

The larger-fan bounds narrow what remains. Write \(D=\Delta(H)\), \(k=|V(H)|-2r\), and \(b=|E(B)|-|V(B)|+1\) for the cycle rank of the **chord graph** \(B\). The exact screens exclude chord-graph radius at most two and exclude \(4\le D\le16\) as well as \(D=18,20\). For \(D\ge17\), any remaining candidate needs \(b>k+2\); for \(D\ge33\), it needs \(b>6(k+2)/5\). The evidence favors the inequality. A denser, higher-degree fan is not ruled out, and the general statement remains unproved.
