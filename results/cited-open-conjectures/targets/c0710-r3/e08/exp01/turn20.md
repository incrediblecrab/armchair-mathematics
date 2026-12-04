REPORT:

**No counterexample.** At \(N=57\), the exact maximum among progressions containing a pair from any of the 3,301 fully tested rank-one classes was **12**, with no bound on \(|q|\). The benchmark \(a=1,q=24\) attains it at indices \(0,1,2,5,7,12,15,22,26,35,40,51\). The rank-one method gives substantial exclusions, but it does not prove \(Q(57)=12\).

**Leading pair.** Among the 13-index patterns passing the 419 reconstructed four-index cuts, 7,352 translation-normalized patterns contain a translate of \(\{0,1,12,23,24\}\). Take
\[
A=(0,1,12,24),\qquad B=(0,12,23,24).
\]
Writing \(f_A(t)=\prod_{i\in A}(t-i)\), the identity \(f_B(t)=f_A(24-t)\) verifies the square twist exactly. On \(y^2=f_A(t)\), put \(z=-33t/(t-12)\), \(Y=198y/(t-12)^2\). The common curve and coordinate comparison are
\[
E:Y^2=z(z+66)(z-3),\qquad z'=-66-z.
\]

The free generator is \(G=(-33,198)\); the torsion is \(O,(-66,0),(0,0),(3,0)\). Reduction orders 8 and 28 at 5 and 29 bound the torsion by four. At the root \(-66\), the two isogeny-descent image bounds have sizes 8 and 1, giving rank at most one; \(2G=(169/16,-5005/64)\) is nontorsion. For the ordinary projective height \(H\), exact duplication gave
\[
-\tfrac13\log(20738916)\le 2\hat h(P)-\log H(z(P))
\le\tfrac13\log(39601).
\]
Using \(8G\), any putative proper generator divisor has \(H(z)\le404\); all nine rational point coordinates in that range already belong to \(\langle G,E[2]\rangle\).

The comparison gives \(|m^2-n^2|\le9\). For unequal squares this forces \(\max(|m|,|n|)\le5\); none of the 24 tested coordinates worked. For equal squares, the four torsion translations, including the projective pole, left exactly \(z=\infty,-33,-66,0\). Thus the only candidate slopes \(t=-a/q\) were **\(0,12,24,\infty\)**. At \(0\) and \(24\), the only possible signs require the nonsquare products \(24\) and \(552\), respectively. At \(12\) the terms have mixed signs; \(\infty\) means \(q=0\). **The leading five-index set is impossible for either sign of \(q\), even counting zero.**

**Coverage and limit.** Grouping all 395,010 four-subsets by cross-ratio and rational square twist gave 11,563 model classes. The 3,301 fully tested classes accounted for 9,696,228 unordered pairs of distinct four-subsets. Only five classes admitted any simultaneous realization; their exact 57-term maxima were \(8,9,11,11,12\). Targeted rank-one tests on the remaining patterns reduced the original four-cut cohort from **189,734 to 115** translation-normalized patterns, or **424,276 to 224** counting placements. These counts do not assume the unavailable historical five-index and join tables.

The limitation is concrete. Of the 115 remaining patterns, 13 have explicit positive-difference witnesses for *every* four-subset individually. An independent permutation-and-twist audit proves that 11 of those 13 have **no rank-one pair**. For example, in \((0,1,3,11,22,25,32,36,41,42,48,49,55)\), the only repeated models \(Y^2=x(x-u)(x-v)\) are \((u,v)=(23,119),(30,52),(621,624)\); four independent Kummer images certify rank at least two on each. This is a blind spot of the method, not a realized progression. The evidence favors the conjecture, but the unrestricted maximum remains unresolved.
