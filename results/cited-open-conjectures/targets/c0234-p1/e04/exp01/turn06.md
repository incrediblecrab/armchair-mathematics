REPORT:

No counterexample. The tripling construction gives a girth cycle over **every** prime power \(q\ge4\) for \(m=5\), over every such field except \(q=5,7\) for \(m=4\), and over every such field except \(q=5\) for \(m=7\). At all three exceptions, the unrestricted half-word test found a girth cycle. Thus the conjectured girths **24, 30, and 42** hold for all \(q\ge4\) at \(k=(19,20),(25,26),(37,38)\), respectively.

**Exact certificates where tripling fails.** I enumerated all monomial seeds normalized by \(z_1=1\), all nonzero scalings, and all projective fixed points. In each row, every fixed orbit met \(0,-1\), or \(\infty\). The last two columns give the unrestricted replacement; spaces only group digits.

| \(q,m\) | Normalized seeds | Fixed points across seeds and scales | First half \(w\) | Second half |
|---|---:|---:|---|---|
| \(5,4\) | 2 | 8 | `113 244 242 243` | \(-w\) |
| \(7,4\) | 4 | 16 | `111 111 242 142` | \(-w\) |
| \(5,7\) | 28 | 84 | `111 331 343 111 244 444 244` | \(w\) |

To replay, start at the zero edge, alternately add the next digit to \(l_0\) and \(r_0\), keep the opposite endpoint fixed, and solve (1) in increasing coordinate order, setting \(l_1=l_2\). In both dimensions of each pair, the replay returned **both endpoints to zero**, verified every cyclic adjacency, and counted respectively **24, 24, and 42 distinct vertices**. These are failures of tripling, not of the conjecture.

**Why the field search is conclusive for these targets.** Put \(K=\prod_i z_i\) and \(d=\gcd(m,q-1)\). The cyclic Möbius matrix has trace \((-1)^m\) and determinant \(Ks^m\), so its normalized eigenvalue equation is \(y(1-y)=Ks^m\), valid also in characteristic two. Summing over \(y\) by multiplicative characters gives at least \(q-2-(d-1)\sqrt q\) eigenvalue–scale pairs, hence at least that many projective fixed-point–scale pairs. Every forbidden cyclic orbit hits zero: \(0\mapsto\infty\mapsto-1\). For each of the \(m\) possible zero positions, the return numerator after removing its initial nonzero scale factor has nonzero constant term and degree at most \(\lfloor(m-1)/2\rfloor\). Thus **every seed** lifts whenever
\[
q-2-(d-1)\sqrt q>m\lfloor(m-1)/2\rfloor.
\]
Uniform sufficient cutoffs are \(q\ge20,37,75\) for \(m=4,5,7\). Below them I tested the fields not covered by the inequality. Seeds exist throughout: for \(m=4\) use \((1,t,-tD,D)\), \(D=(1+t)/(t-1)\), or all ones in characteristic two; for \(m=5\) use \((1,t,-t,x,-1-x)\), \(x=t/(1+t)\); for \(m=7\) use the two seed families in the research log, avoiding poles and zero weights.

**Explicit successful lifts.** The following rational \(b\)-orbits also passed exact equation-(1) replay in both target dimensions. They reduce directly to every characteristic outside the indicated set.

| \(m\) | Cyclic \(b\)-orbit | Excluded characteristics for this orbit |
|---|---|---|
| 4 | \((-5,-7/5,-2/7,1/6)\) | \(2,3,5,7\) |
| 5 | \((-3/4,1/3,2,-1/2,2)\) | \(2,3\) |
| 7 | \((1/5,-2,-3/2,-1/3,2,-2/5,1/2)\) | \(2,3,5\) |

To rebuild one, concatenate \((-1-b_i,b_i,1)\) into weights \(Z_1,\ldots,Z_n\), \(n=3m\). Set \(w_1=1\), \(w_{i+1}=1/(Z_iw_i)\) for \(i<n\), and \(h=Z_nw_n\). For even \(n\), append \(-w\); for odd \(n\), append \(w\) with its odd-indexed entries divided by \(h\) and even-indexed entries multiplied by \(h\). Tripling is therefore promising as a construction, but its failures alone are not evidence against the girth conjecture.
