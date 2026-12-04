REPORT:
**The edge-deletion screen excludes every cycle rank \(81\le c\le100\).** Only one consequence of the joint inequalities was needed: in a minimal violator, no nonbridge edge can meet a vertex of total degree two. Combined with the supplied lower-rank exclusions, this raises the necessary rank for a counterexample to **\(c\ge101\)**. It does not settle the conjecture at higher ranks.

Take a violator of least rank and then least order, excluding even paths. The supplied reductions give at most one leaf per support, \(t^2<4\Delta\) for the leaf count \(t\), and \(h=n-2\mathrm{rad}\ge\max(41,\Delta-2)\). Degree excess gives \(\Delta\le 2c+t\le200+t\), hence \(\Delta\le230\).

Deleting a nonbridge must strictly increase \(R\): deletion cannot lower the radius, and the remaining graph still has positive rank. At a degree-two vertex on a cycle, delete the edge to its smaller-degree neighbor, of degree \(d\). Relative to the deleted weight, the gain on the remaining edges is at most \(2(\sqrt2-1)<1\) for \(d=2\). For every integer \(3\le d\le230\), integer square-root bounds certified
\[
(\sqrt2-1)+\bigl(\sqrt{d/(d-1)}-1\bigr)(d-2+\sqrt2)<1.
\]
Thus every nonbridge endpoint has total degree at least three.

The resulting exact bounds on \(F=n-2R\) are below. The upper bound increases with \(c\), so the last column covers the entire rank interval.

| \(\Delta\) | Certificate \((a,p,B)\) | \(t\le\) | \(h\ge\) | \(F\le\) at \(c=81\) | \(F\le\) at \(c=100\) | \(h-F\ge\) |
|---|---|---:|---:|---:|---:|---:|
| 24–48 | \((3/20,1/3,3/4)\) | 13 | 41 | \(2003/60\) | \(469/12\) | \(23/12\) |
| 49–72 | \((1/6,3/8,4/5)\) | 16 | 47 | \(781/20\) | \(2723/60\) | \(97/60\) |
| 73–230 | \((1/5,5/12,9/10)\) | 30 | 71 | \(1757/30\) | \(397/6\) | \(29/6\) |

To reproduce the certificate, put \(L=p-a\). Charge a bridge endpoint of degree \(d\) by \(b(1)=B-p\) or \(b(d)=p(1-2/d)\) for \(d\ge2\). For a nonbridge endpoint with \(k\) nonbridge neighbors in a component of order \(s\) after bridge deletion, charge
\[
b(d)-L+\frac{2L(1-1/s)}{k}.
\]
For endpoint degrees \(i\le j\), the nonbridge charge sum is at least \(2a(1-u)-2Lu/(j+1)\), where \(u=1/i+1/j\): replacing each \(k\) by \(\min(d,s-1)\) gives a lower bound minimized at \(s=j+1\).

For every degree pair in each box, I checked that the applicable charge sum or lower bound \(q\) covers the exact edge contribution \((1/\sqrt i-1/\sqrt j)^2\) to \(F\). The rational test is \(u-q\le0\) or \(ij(u-q)^2\le4\). Summing charges gives
\[
F\le 2a(c-1)+Bt-2L,
\]
because contracting the components after bridge deletion gives a tree, whose sum of \(2-\deg\) is \(2\). Every box therefore contradicts the required **strict** inequality \(F>h\). No profile survived to require graph realization or eccentricity computation.
