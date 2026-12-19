REPORT:

**The three-atom hypothesis is ruled out for every odd \(b\ge3\).** Every admissible disjoint triple contains an \(n\)-element zero sum, even when the three step pairs \((d,e)\) are chosen independently. This gives no counterexample to the conjecture; it does not prove the conjecture for other sets.

The decisive test was on **pairs**. Each atom has \(h=2b+1\) points and sum zero. A zero sum of size \(b\) in a pair can be joined to the whole third atom; a zero sum of size \(b+1\) has a complement of size \(2h-(b+1)=n\) in that pair. Call two atoms compatible if they are disjoint and avoid both obstructions. A counterexample requires three pairwise compatible atoms.

For \(b=3,5,7,9,11\), exhaustive enumeration using the exact progression index-sum intervals gave respectively **24, 20, 274, 160, 818** compatible mates, summed over normalized first-atom representatives, but **zero compatible triples in every case**. As a reproducible check, at \(b=5,n=16\), taking \(d=e=1\) and the maps \((x,y)\mapsto(x,ty)\) for \(t=1,-1,3\) gives 33 distinct points and exactly **4,141,473** zero-sum 16-element subsets.

For every odd \(13\le b\le401\), the computation found a common obstruction. Normalize at an atom with a unit step, if one exists. Every compatible mate must put its entire long progression on the **same height-1 row**. Three such progressions need \(3(b+1)=n+2\) distinct sites on a row of size \(n\). If all steps are even, no pair is compatible. Across this range, of the **4,723,290** projected matrix and step classes requiring exclusion, **4,722,120** were excluded by attainable pair zero sums and **1,170** by forced point collisions; none remained.

For **all odd \(b\ge403\)**, the row obstruction follows from a finite rational-interval certificate, not extrapolation. Write \(N=n/2\), let \((u,v)\) be the second row of the relative matrix, and put \(m=\gcd(u,N)\). A pair has a \(b\)-element zero sum whenever there are integers \(a,t\ge6\) with
\[
(b+8)/2\le a+t\le b-4,\qquad a+vt\equiv0\pmod m.
\]
Indeed, these bounds permit heights \(2a,2t\) using \(b\) points total and at least four from each progression. The exact index-sum intervals then attain every even horizontal coordinate in each atom; the congruence lets the two heights cancel after applying the matrix.

For \(\alpha=((1-v)\bmod N)/N\), the **615** intervals \([(j+7/20)/t,(j+13/20)/t]\), \(6\le t\le35,\ 0\le j<t\), together with the four radius-\(1/100\) neighborhoods of \(0,1/3,2/3,1\), covered \([0,1]\) with **zero gaps** in exact rational arithmetic. On the 615 intervals take \(a=N\{t\alpha\}-t\). The endpoint and third-neighborhood bounds leave only \(u\equiv0,\ v\equiv1\pmod N\). For those matrices, two all-even atoms collide on the short row: they need \(2b>N\) even-coordinate sites. With a unit step in the normalized atom, any nonaligned mate instead supplies 5 long and 4 short points of image height \(N+13\); the normalized atom supplies \((b-11)/2\) long and \((b-7)/2\) short points of height \(N-13\) with arbitrary horizontal sum. That gives the required pair zero sum and leaves only the impossible height-1 packing.
