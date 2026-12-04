REPORT:
**No counterexample.** All 18,432 planar-order constructions from two copies of the tight cubic core \(GP(8,2)\) satisfy \(\chi_f(G)\le 8/3\). In fact, keeping every old vertex’s marginal at least \(3/8\), both adjacent new vertices can receive at least \(7/16\). The proposed construction is therefore ruled out; this does not settle the general conjecture.

I maximized the common new marginal \(z\) subject to \(\Pr(A),\Pr(B)\ge z\) and \(\Pr(A\cup B)\ge 2z\). For each symmetry class of marked constructions, rational primal and dual certificates were checked in integer arithmetic and had equal objectives.

| Exact optimum \(z\) | Marked classes | Labeled constructions | Structural distinction |
|---|---:|---:|---|
| \(7/16\) | 33 | 13,824 | A 5-cycle contains \(xy\) |
| \(1/2\) | 13 | 4,608 | No 5-cycle contains \(xy\) |

The 5-cycle explains the entire loss: an independent set takes at most two of its vertices, and its three old vertices already require total marginal \(9/8\). Thus \(2z\le 2-9/8=7/8\). In every other case, only the edge bound \(2z\le1\) is needed.

**Rebuildable worst-case certificate.** Label each core by \(a_i=i,\ b_i=8+i\), with edges \(a_i a_{i+1},a_i b_i,b_i b_{i+2}\) modulo eight. Delete \((0,1)\) on the left and \((8,10)\) on the right, deleting both vertices in each pair. Match left ports \((2,8,7,9)\) to right ports \((12,14,0,2)\) in order; subdivide the first two joins by \(x,y\), respectively, and add \(xy\).

Choose one of these eight pairs of local vertex masks uniformly, with bit \(i\) selecting vertex \(i\):
```
(9288,8789)   (35920,38949)  (52256,51221)  (39236,16554)
(4520,8784)   (25236,12936)  (25236,38978)  (5032,16554)
```
Each pair selects an independent set of old vertices. Of the 28 old vertices, 27 occur three times and one occurs four times. In three samples only \(x\) can be added, in three only \(y\), in one either, and in one neither. Add the sole eligible vertex when there is one and split the either case equally. This gives \(\Pr(A)=\Pr(B)=1/2\), \(\Pr(A\cup B)=7/8\), and \(\Pr(x\in I)=\Pr(y\in I)=7/16\) exactly.
