REPORT:

**Both proposed size vectors are ruled out.** For each, the exact maximum number of simultaneously critical heavy quotient arcs is **8** among strongly 3-connected blow-ups with no \((3,3)\) vertex. Requiring nine was UNSAT for both vectors. Neither admits a quotient in which every heavy arc is critical.

| Fibre sizes, in order | Critical / heavy quotient arcs in an example attaining 8 | Quotient row masks |
|---|---:|---|
| \((2,2,2,2,1,1,1,1,1)\) | 8 / 24 | `28,493,65,258,104,152,21,296,138` |
| \((3,2,2,2,1,1,1,1,1)\) | 8 / 22 | `264,241,130,261,100,148,276,38,76` |

Bit \(j\) of row \(i\) denotes \(i\to j\), numbered from zero. The examples were expanded and checked directly over all 92 and 106 allowed vertex-deletion sets, respectively.

The exclusion also has a counting certificate independent of the SAT upper bound. In a sole-crossing cut \(U\to W=\{xy\}\), heaviness forces both \(U-\{x\}\) and \(W-\{y\}\) to be nonempty. A twin \(x'\in U\) would also send to \(y\). If \(x'\in W\), then \(U-\{x\}\) cannot send to \(x\) (it would also send to \(x'\)) or to \(W\), contradicting strong connectivity after deleting the separator \(S\). If \(x'\in S\), exchanging \(x'\) for \(y\) in the separator leaves no arc from \(U\cup\{x'\}\) to \(W-\{y\}\). Reversing arcs handles a twin of \(y\). Thus **only arcs between singletons can be critical and heavy**.

Let \(r,s\) count expanded vertices with high outdegree and high indegree, respectively, and \(c\) those high on both sides. At least \(3n+\max(r,s)\) arcs are required, and at most \(3(n-c)\) are nonheavy. I compared the resulting lower bound \(\max(r,s)+3c\) with the number of eligible ordered singleton pairs. Grouped by the number \(t=0,\ldots,5\) of high-on-both-sides singletons, the **minimum excess over available pairs** was `1,2,4,4,5,4` across 315 degree-role orbits at \(n=13\), and `1,3,4,5,5,5` across 630 orbits at \(n=14\). Every excess is positive: at least one heavy arc must be noncritical.

This rules out these two families, not other twin substitutions or the general \(k\ge3\) analogue.
