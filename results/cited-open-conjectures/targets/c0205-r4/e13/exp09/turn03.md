REPORT:
**The two-cycle construction is ruled out at \((k,n)=(3,18)\), for every mixed-block completion.** All 1,600 sampled matrices passed expansion but had at least two forced entries on the first cycle. A separate exact shore calculation excludes all \(10\times10=100\) choices of one diagonal edge per cycle, without restricting the mixed blocks.

For the exclusion certificate, suppose a nonmatching heavy entry is the sole crossing from a row shore \(X\) to a column shore \(Y\). Deleting two separator vertices gives \(|X|+|Y|=16\). Write \((w,x)\) for the low and high row counts in \(X\), and \((z,y)\) for the low and high column counts in \(Y\). A pure-high shore has at least one more high neighbor than its size: on the crossing cycle it contains exactly one of the two neighbors of the opposite endpoint. It also has three low neighbors, exceeding the sole-crossing bound of \(|\text{shore}|+3\). Thus \(w,z\ge1\); both are at most 5 because each shore avoids the opposite endpoint’s three low neighbors.

Let \(a,b\) count the low-low edges with row in \(X\), respectively column in \(Y\). No edge counts twice. Expansion on the low rows and, dually, the low columns gives
\[
w+3\le10-y+a,\qquad z+3\le10-x+b.
\]
Since \(w+x+z+y=16\) and \(a+b\le2\), both inequalities are equalities and \(a+b=2\). This leaves 90 local states when the two low-low edges are distinguished.

At a shared head, the two row shores are disjoint by Lemma 2.1. Hence \(x+x'\le10\) and \(a+a'\le2\). Substituting \(x=7-z+b\) gives \(z+z'\ge6\), **with equality only if the two shores together contain both low-low edge rows**. At a shared tail, the column shores are disjoint and avoid its three low neighbors, so \(z+z'\le5\).

Along the nine edges of an opened cycle, starting at its exposed row, these bounds alternate. Exact enumeration gives just one sequence:
\[
(z_1,\ldots,z_9)=(5,1,4,2,3,3,2,4,1).
\]
Every shared-head sum is exactly 6. Thus neither low-low edge row can be adjacent to any of the eight internal heads across the two paths: it belongs to a shore whose sole crossing into that head is heavy. **Only two high columns remain, but each low-low edge row needs three distinct high neighbors.**

No candidate therefore reached the 172-deletion replay. This excludes the prescribed family, not a counterexample elsewhere, and does not settle the general \(k\ge3\) question.
