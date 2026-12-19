REPORT:

**No counterexample.** All **1,754** labeled admissible redistributions at \(k=5\) admit an unscaled \((11:5)\)-coloring. The exact computation gives a coloring construction for **every \(k\ge2\)** in this fixed-parity, shortest-face family, not just the neighboring values tested.

| \(k\) | Admissible labeled length vectors | Integer-hull vertices | Certified coloring |
|---:|---:|---:|---:|
| 2 | 1 | 1 | \((5:2)\) |
| 3 | 27 | 27 | \((7:3)\) |
| 4 | 278 | 27 | \((9:4)\) |
| 5 | 1,754 | 27 | \((11:5)\) |
| 6 | 8,130 | 27 | \((13:6)\) |

**Why the search is exhaustive.** Write \(h=2k+3\). The suppressed core has 16 vertices and 26 edges, with no parallel edges. In cap \(i=0,1\), put \(w=i,\ x=i+2\) on the four-vertex seam. In edge order
\[
xa,xb,ya,yb,ab,\;yc,yd,zc,zd,cd,\;zw,
\]
the cap lengths must be
\[
(p,q,q,p,h-p-q,\;t,s,s,t,h-t-s,\;r).
\]
The seam lengths must alternate \(U,V,U,V\), with
\[
U+V+p+q+t+s+r=h
\]
in each cap. All seven summands are positive odd integers; only \(U,V\) are shared. These equalities do not assume symmetry: replacing \(xay\) by \(xby\) in one shortest face gives an odd cycle, so the replacement cannot be shorter. The reverse replacement in the other face forces equality. The same argument applies to \(ycz,ydz\). The triangular face equations then give the displayed cap lengths, and the two caps force opposite seam lengths to agree.

At \(k=2\) all seven summands are 1. To increase \(k\) by one, add 2 either to one shared seam parameter or to one of the five private parameters in **each** cap. These are \(2+5^2=27\) directions. Every integer assignment decomposes into \(k-2\) such steps: after the seam increments, the two caps have equal numbers of private increments and can be paired arbitrarily. Exact enumeration found **589 simple core cycles, 296 odd**. Their minimum odd length at the base was 7. Each direction lengthens every odd cycle by at least 2 and every face by exactly 2, so every resulting graph has odd girth exactly \(h\).

**Rebuildable coloring certificate.** At the base, label the seam \(0,1,0,1\), and label \((a,b,y,c,d,z)\) in cap \(i\) by \((1,1,2,3,3,4)+i\bmod 5\). Give label \(j\) the colors \(\{j,j+2\}\bmod 5\). For each increment, form the core subgraph consisting of the edges whose chain lengths **do not** increase. All 27 such subgraphs were checked to be bipartite. Take a bipartition of all core vertices, including isolates, and give each side its own fresh color. The two sides are complementary core subsets of mass one.

After \(k-2\) steps this gives exactly \(2k+1\) colors with marginal \(k\) at every core vertex. On an unchanged chain the endpoint overlap does not grow; on a lengthened chain it grows by at most one while the length grows by two. Thus every odd chain of length \(L\) retains the exact extension inequality \(z\le (L-1)/2\). Extending along its private interior gives the claimed coloring of the expanded graph. This rules out the redistribution hypothesis, including nonuniform weight certificates, without settling the conjecture outside this family.
