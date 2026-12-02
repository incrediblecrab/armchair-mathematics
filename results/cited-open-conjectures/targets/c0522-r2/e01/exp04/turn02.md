REPORT:

The projective-plane family attains the conjectured upper value exactly: **\(B=0,\ C=1,\ \delta=2k+1\)** for every odd prime power \(q\ge3\). Every graph in the family is minimally \(k\)-extendable, but none is a counterexample.

| \(q\) | \(\nu\) | \(k\) | \(\delta\) | Edge deletions with a certified nonextendable \(k\)-matching |
|---:|---:|---:|---:|---:|
| 3 | 26 | 10 | 21 | 273/273 |
| 5 | 62 | 27 | 55 | 1,705/1,705 |
| 7 | 114 | 52 | 105 | 5,985/5,985 |
| 9 | 182 | 85 | 171 | 15,561/15,561 |

For \(q=3\), an independent matching recursion checked all **230,230** six-vertex residual sets; none lacked a perfect matching.

**Construction and certificate.** Take points and lines to be two copies of the normalized nonzero triples over \(\mathbb F_q\) (first nonzero coordinate \(1\)). Join each copy into a clique, and join a point to a line exactly when their dot product is nonzero. This gives a connected graph \(G\). Set \(\nu=2(q^2+q+1)\) and \(2k=\nu-(q+3)\), so \(\nu\le4k\). Each vertex has exactly \(q+1\) nonneighbors other than itself, giving \(\delta=\nu-1-(q+1)=2k+1\).

Every even vertex set of size at least \(q+3\) has a perfect matching. If both class sizes are even, pair within the cliques. If both are odd, one cross edge suffices. Without a cross edge, every selected point is incident with every selected line. Two distinct points share only one line, so one class must be a singleton, and the other has at most \(q+1\) vertices. That gives at most \(q+2\), a contradiction. This proves \(B=0\) and also supplies a perfect matching of \(G\).

For every edge \(xy\), let \(S\) consist of \(x,y\) and the \(q+1\) nonneighbors of \(x\). Deleting \(xy\) isolates \(x\) in \(S\). Its complement has even size \(2k\ge q+3\), so it has a perfect matching: this is a \(k\)-matching that cannot extend after deletion. Thus \(C=1\). The gap \(g=\delta-(2k+1)\) stays zero as \(k\) grows; the family confirms sharpness, not the conjecture in general.
