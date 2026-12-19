REPORT:

**The vertex-set hypothesis is false.** There is a connected nonpath graph with \(\max_H F(H)=261<270=Q\). It is **not** a counterexample to the paper: its Randić index is \(128\) and its radius is \(3\).

Start with \(K_{8,255}\) and attach one private leaf to each of its 263 vertices. Call the original vertices *parents*. For any \(H\), each parent–leaf pair contributes at most one vertex to \(N[H]\setminus H\): if neither belongs to \(H\), the leaf cannot neighbor \(H\); otherwise at most one lies outside \(H\). Thus the boundary has size at most 263. For nonempty \(H\), both component counts are at least one, so \(F(H)\le261\); the empty set scores zero. Taking **all parents** attains 261, since the boundary consists of all 263 leaves and both graphs in the component penalties are connected.

The edge counts by endpoint degrees are 8 of type \((1,256)\), 255 of type \((1,9)\), and 2040 of type \((9,256)\). Hence
\[
R=\frac8{16}+\frac{255}{3}+\frac{2040}{48}=128,\qquad Q=526-2R=270.
\]
Every parent has eccentricity \(3\), and every leaf has eccentricity \(4\): a farthest vertex is the private leaf of another parent in the same bipartition class. Thus \(R-\mathrm{rad}=125\).

The obstruction persists at unbounded sizes. Replacing \(255\) by \(k^2-1\) gives
\[
Q-\max_H F(H)=\frac{k^3-16k^2+29k-32}{3k}.
\]
At \(k=15+x\) the numerator is \(x^3+29x^2+224x+178\), positive for every integer \(x\ge0\). Throughout this range the radius stays \(3\), while the leaves attached to degree-nine parents alone contribute \((k^2-1)/3>3\) to \(R\). So even **exact** maximization over \(H\) cannot certify the paper’s inequality universally; the computation does not refute the inequality itself.
