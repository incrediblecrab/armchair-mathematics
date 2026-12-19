REPORT:

**No counterexample exists at \(n=p+q+5\).** For every \(p,q\ge1\), the exact maximum cardinality is
\[
2^n w(n,p,q)=M
=2\max\{L(p+4,2),\ (p+3)(q+3),\ L(q+4,2)\},
\qquad L(d,h)=\sum_{i=0}^h\binom di.
\]
All three terms are attained by products: choose \(A+B=2\), allow at most \(A\) holes on \(p+2A\) coordinates and at most \(B\) ones on a disjoint \(q+2B\) coordinates, and leave the last coordinate free. This settles the slack-five hypothesis, not the general conjecture.

**Saturated rows.** With bit 0 denoting the first middle coordinate, the exact self-tests gave just six triples \((u,A,B)\):
\[
(0,0,2),\ (1,0,2),\ (3,1,1),\ (7,1,1),\ (15,2,0),\ (31,2,0).
\]
Reverse-complement reduces these to \(u=2^{2A}-1\), exchanging \(p,q\) when necessary. Compatibility with that row forces every set to have at most \(A\) holes on the first \(d=p+2A\) coordinates and at most \(k=B+1\) ones on the last \(e=q+2B+1\).

On the boundary with \(i\) holes and \(k\) suffix ones, two members disjoint in both their hole sets and their suffixes would omit only \(e-2k=q-1\) common coordinates. Thus direct-product EKR bounds the boundary density by \(\max(i/d,k/e)\); for \(i=0\) this is ordinary EKR. Its dimension conditions hold since \(d\ge2i\) and \(e\ge2k\). Write \(S\) for the resulting layer bound in the question and \(P,C,Q\) for the three product sizes in the displayed maximum, **including** the factor 2. The exact gaps cover both parameter orders:

| \(A\) | Region | Product minus \(S\) |
|---:|---|---|
| 0 | All | \(Q-S=0\) |
| 1 | \(e\le2d\) | \(C-S=0\) |
| 1 | \(e\ge2d\) | \(Q-S=e(e-2d)/2+3e/2-d+4\) |
| 2 | \(2e\le d\) | \(P-S=0\) |
| 2 | \(d/2\le e\le d\) | \(C-S=(d-1)(e-d/2)+2d-6\) |
| 2 | \(e\ge d\) | \(C-S=(d-2)(e-d)+(d^2+3d-12)/2\) |

Every gap is nonnegative; in the last two rows \(d=p+4\ge5\).

**Unsaturated rows.** The exact weighted-clique search gave a stronger bound than the proposed large-\(p\) estimate: the unsaturated optimum is **\(22+10\max(p,q)\)**. Here is a common upper-bound transcript for all parameter pairs. Form vertices from self-compatible rows with budget \((1,0)\) or \((0,1)\); join two if their traces differ and they pass both trace tests. There were 24 vertices and 183 edges. Enumerate cliques in increasing vertex order. For each clique, let \(c\) count the zero-budget traces compatible with every selected vertex, **including** the selected traces themselves. Since zero-budget rows are mutually compatible, \(c\) is exactly the maximum occupied-trace count for that clique.

```text
positive rows m    0   1    2    3     4     5     6     7    8   9  10
cliques            1  24  183  684  1485  2022  1779  1008  354  70   6
maximum c         32  31   30   29    28    27    26    25   24  23  22
```

There were no larger cliques. For \(p\ge q\), a clique with \(a\) hole rows and \(b\) one rows therefore scores at most
\[
c+ap+bq\le 32+(a+b)(p-1)\le22+10p.
\]
Equality is explicit: occupy the 22 traces having at least two ones among the first four middle bits; give hole budget one to the ten having at least three, and use zero budgets otherwise. The fifth bit is free. The cut after four bits certifies the required prefix bounds.

The endpoint product exceeds this exact unsaturated optimum by \(2L(p+4,2)-(22+10p)=p(p-1)\). Thus unsaturated tables tie the best product only at \(p=q=1\); everywhere else they lose strictly. Complementation covers \(p<q\).
