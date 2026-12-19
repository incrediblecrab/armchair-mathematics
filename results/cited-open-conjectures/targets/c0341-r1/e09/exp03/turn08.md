REPORT:

**No counterexample was found.** On the 17-, 20-, and 23-vertex expansion seeds, the maximum strict-test margin was exactly **\(-1\)** over every terminal weighting \(p\in\{1,2\}^{V(B)}\) and every eligible odd subdivision, for **every \(k\ge2\)**. The search did produce an infinite family whose fractional chromatic numbers approach the conjectured bound from below for each fixed \(k\).

**Rebuild the family.** Start with \(B_1=C_5\) in cyclic order \(0,1,2,3,4\). Mark edge \(23\) and set \(v=0\). At each expansion, let \(x,y\) be the neighbors of \(v\) and \(z=|V(B)|\). Add edges \(xz,yz\) and the path \(v,z+1,z+2,z\). Mark \(v(z+1)\), then set \(v=z+2\) for the next expansion. Stop after \(t-1\) expansions. The stretch vector is \(s_e=k-1\) on every marked edge and zero elsewhere; all weights are one.

| Seed order | Seed \(A\) | \(k=2:\ D_{\min},\ \chi_f\) | \(k=3:\ D_{\min},\ \chi_f\) |
|---:|---:|---:|---:|
| 17 | 6 | \(5,\ 27/11\) | \(10,\ 37/16\) |
| 20 | 7 | \(6,\ 32/13\) | \(12,\ 44/19\) |
| 23 | 8 | \(7,\ 37/15\) | \(14,\ 51/22\) |

In general, put \(L=2k+1\). The seed has \(A=t+1\): an expansion gains one independent vertex, and the only way to take two new vertices is to take \(z,z+1\), which can be replaced by \(v\) in the old seed. Its plane embedding has \(2t\) pentagonal faces. Each needs at least \(k-1\) stretches, and each edge is counted twice, giving \(D\ge t(k-1)\). The marked repair attains this. Its initial cycle has length \(L+2\); at each expansion, cycles avoiding the new private path fold back to the old graph by identifying \(z\) with \(v\), while cycles using that path need at least \(L+2\) edges. Thus the odd girth is exactly \(L+2\). The subdivision identity gives
\[
|V|=Lt+2,\qquad \alpha=A+D=kt+1.
\]

**The independence ratio is the exact fractional chromatic number here.** A matching \((Lt+2:kt+1)\)-coloring can be built inductively. Maintain also a map to \(C_L\) identifying the two neighbors of the next \(v\). On the initial \(C_{L+2}\), use cyclic translates of \(\{0,2,\ldots,2k\}\) for the coloring and map consecutive positions starting at \(v\) to their residues modulo \(L\). At expansion, append the \((L:k)\)-coloring pulled back from \(C_L\). One fresh color is unused at \(x,v,y\); give \(z\) the set at \(v\) with one color exchanged for that spare. At the new index \(t\), the endpoint sets now share \(kt\) colors and the palette has slack \(a-2b=t\). Every two path edges can replace \(t\) shared colors by colors outside both sets: the intermediate vertex has \(b\) colors outside the union of the pre- and post-exchange sets. After \(k\) exchanges the final edge is disjoint. To maintain the auxiliary map, normalize \(v\mapsto0,\ x,y\mapsto1\) and map the private path along \(0,-1,\ldots,-(L-2),3,2\bmod L\); it folds at the next expansion vertex. Hence the exact gap is
\[
\frac{2k+1}{k}-\chi_f
=\frac{1}{k(kt+1)}.
\]
For example, \(k=2,t=64\) gives odd girth \(7\) and \(\chi_f=322/129\), short by \(1/258\). Thus **no fixed positive improvement is possible for odd girth**; this does not settle the paper’s ordinary-girth question.

**Scope of the exclusions.** For the three tabulated seeds, exact independent-set enumeration gave \(\max_p(p(V)-3A)=-1\). For every binary weight mask, rational pentagon packings of value at least \(p(V)-2A\) were certified with edge loads at most \(\min(p_u,p_v)\). Since every pentagon needs \(k-1\) stretches, \(D\ge(k-1)(p(V)-2A)\), proving the all-\(k\) margin bound above. Independently, a finite terminal-state search found actual \((2k+1:k)\)-colorings for **every eligible odd subdivision of this repeatable chain**, at arbitrary depth, for \(k=2,3,4,5\).

On the **26-vertex bisected hexagonal bipyramid**, the unit-weight \(k=2\) search excluded every triangle-free spanning edge selection: none had \(A\le9\), and none with \(A=10\) admitted the required \(D\le1\). Arbitrary binary terminal weights were also excluded for every selection invariant under a \(120^\circ\) rotation, without requiring the weights or repair to respect that symmetry. Asymmetric selections with nonuniform weights and other non-expansion seeds remain unresolved. The expansion search is therefore sharp as a source of near misses, but gives no evidence that the conjecture is false.
