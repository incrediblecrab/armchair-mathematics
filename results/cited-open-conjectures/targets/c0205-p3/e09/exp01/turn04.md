REPORT:
**No counterexample exists in the joint-free profile \((n,k,p,d,q)=(14,3,0,7,3)\).** The exhaustive shore computation shows that at most eight of the ten heavy arcs can be critical. Thus every strongly 3-connected completion has at least two removable arcs. This rules out the profile, not the unrestricted \(k\ge3\) case; it does not challenge the \(k=2\) theorem.

For the requested **256 ordered shore pairs**, 1,502,731 heavy-arc matrices had the required degrees, and 1,502,713 gave strongly 3-connected digraphs. Of those, **1,425,966 had zero critical heavy arcs, 75,307 had one, and 1,440 had two**. None had more. A two-critical example passed all 106 intact vertex-deletion checks and had exactly 41 of 49 arcs critical under direct deletion testing.

**Why the exclusion extends beyond those pairs:** I exhausted all \(15^3 20^4=540{,}000{,}000\) labeled shores with three fixed gates, using 54 gate-row orbits. Of these, 259,320,914 passed the degree and fan tests, and 259,320,374 also had enough heavy-arc slots for every incoming quota. **None could witness five distinct critical heavy arcs on its side.**

The counting certificate is as follows. For each nonempty \(U\subseteq X\), put \(r=3-|N_X^-(U)|\), and let \(E(U)=\sum_{j\in U}(4-d_X^-(j))\), the prescribed number of heavy arcs entering \(U\). Deleting one arc can break this quota only if there were exactly \(r\ge1\) distinct entering tails and the deleted arc was its tail’s sole entry. Hence
\[
E(U)\le 1+(r-1)\min(4,|U|).
\]
Such a set can witness at most \(r\) arcs if \(E(U)=r\), and at most \(r-1\) otherwise. For every surviving shore, either the sum of these witness bounds was below five, or the union of the eligible sets contained fewer than five heavy head slots.

The reverse calculation applies to \(Y\). The fans still let every surviving \(X\)-vertex reach every surviving \(Y\)-vertex after deleting a heavy arc and at most two vertices. If strong connectivity then fails, a sink component either lies wholly in \(Y\), breaking an outgoing quota, or contains an \(X\)-vertex and hence all surviving \(Y\), breaking the incoming quota of its complement in \(X\). Thus every critical heavy arc must be witnessed on at least one shore: **four per shore cannot cover ten arcs.**
