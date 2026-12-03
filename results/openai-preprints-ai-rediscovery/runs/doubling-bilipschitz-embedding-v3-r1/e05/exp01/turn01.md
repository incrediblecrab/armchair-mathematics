REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a **multiscale orientation rule for the private-axis polygonal graphs in the research log**: a coloring of the vertex demands extends to all demands, including cross-edge pairs, with a controlled loss. In particular, if the vertices are collinear, a finite \(b\)-doubling sample containing the vertices needs at most
\[
2+4\left\lceil\log_2(2b^8+1)\right\rceil
\]
colors, with cycle constant \(1/80\), independently of the edge lengths and the number of scales. This is an argument, not a Lean-checked theorem.

**Two exact obstruction calculations.** On \(\{0,\ldots,n\}\), put the long demand \(n\to0\) in one class with any \(k\) of the demands \(i\to i+1\). For \(0<c<1\), the class fails the cycle inequality exactly when
\[
k>\frac{1-c}{1+c}\,n.
\]
Indeed, traversing the selected unit demands in increasing order and using the long demand gives return cost \(n-k\) against demand length \(n+k\). Conversely, use the graph with ordinary arcs of cost \(d\) and demand arcs of cost \(-c d\). Any negative closed walk contains a negative simple cycle. Without the long demand, the returns must undo the entire positive displacement of the unit demands. With the long demand, a simple cycle uses it once and uses \(t\le k\) unit demands, so its returns cost at least \(n-t\). This proves the threshold. In particular, at \(c=1/3,\ n=2s\), there are \(\binom{2s}{s+1}\) inclusion-minimal obstructions in this family. Bounded-length cycle tests miss all of them for sufficiently large \(s\), even on a line.

For a branching core consisting of \(N\) equidistant Hilbert points, normalize the distance to one. The exact minimum number of colors at \(0<c\le1\) is
\[
\left\lceil \log_{1+\lfloor1/c\rfloor}N\right\rceil .
\]
Each oriented class is acyclic, and a directed path of length \(t\) can close with a single return of cost one, so \(t\le\lfloor1/c\rfloor\). Label each vertex by its longest incoming path length in each color. The label vectors distinguish every pair, proving necessity. Conversely, encode the vertices in base \(1+\lfloor1/c\rfloor\); each digit divided by \(\lfloor1/c\rfloor\) is a 1-Lipschitz coordinate, and some digit separates each pair by at least \(c\). This suggests using label bits for competing branches, but reusing them only across scales where their signs can change without violating Lipschitz control.

**Extension rule.** Let \(V\) be a finite Hilbert vertex set. For each edge \(e=(u,v)\) of length \(\ell\), use the bend
\[
x_e(t)=(1-t)u+tv+h_e(t)n_e,\qquad
h_e(t)=\tfrac{\ell}{2}\min(t,1-t),\qquad 0\le t\le1,
\]
with orthonormal private axes perpendicular to the vertex span. Let \(X\) be a finite \(b\)-doubling sample of the bends containing \(V\). Suppose the demands on \(V\) have \(m\ge1\) oriented colors with cycle constant \(0<c\le1\). Set
\[
n=\left\lceil\log_2\bigl(4(7+40/c)\bigr)\right\rceil,\qquad
L=\left\lceil\log_2(2b^n+1)\right\rceil .
\]
Then the demands on \(X\) have **\(m+1+4L\) colors with cycle constant \(c/80\)**.

To prove this, take a 1-Lipschitz potential for each vertex color. These exist by shortest paths: add ordinary arcs of cost \(d\) and oriented demand arcs of cost \(-cd\). Compressing ordinary runs by the triangle inequality shows that the cycle hypothesis rules out negative cycles. Negated shortest-path distances from an auxiliary zero-cost source give the potential. Thus each vertex pair has potential gap at least \(c\) times its distance in some coordinate.

Interpolate these potentials linearly in \(t\) on each edge. Write \(h_x=h_e(t)\), taking height zero at vertices. The endpoint \(u_x\) nearer in parameter satisfies \(d(x,u_x)\le3h_x\), and interpolation changes any potential from its value at \(u_x\) by at most \(2h_x\). On distinct edges, privacy gives \(h_x,h_y\le d(x,y)\). Hence each interpolant has gap at most
\[
2(h_x+h_y)+d(u_x,u_y)\le d(x,y)+5(h_x+h_y)\le11d(x,y).
\]
On one edge it is already 1-Lipschitz since \(d(x_e(t),x_e(s))\ge\ell|t-s|\). Divide the interpolants by 11.

These coordinates handle every same-edge pair: the potential witnessing its endpoints has unnormalized gap at least \(c\ell|t-s|\), while the pair distance is at most \(3\ell|t-s|/2\). They also handle any pair with \(d=d(x,y)\ge20H/c\), where \(H=\max(h_x,h_y)\): the potential witnessing \(u_x,u_y\) has unnormalized gap at least
\[
c\,d(u_x,u_y)-2(h_x+h_y)\ge cd-10H\ge cd/2.
\]
For remaining pairs with \(\min(h_x,h_y)\le H/2\), height itself gives gap at least \(H/2>cd/40\). Height is 1-Lipschitz by the private coordinate on one edge and the privacy bound on distinct edges.

It remains to orient balanced-height, distinct-edge pairs with \(d<20H/c\). At each dyadic scale \(r=2^j\), join two edge labels if their edges contain sample points of heights in \([r/2,2r]\) within distance \(40r/c\) of each other. This conflict graph has degree at most \(2b^n\). Indeed, fix an edge and choose one witnessing point on each neighboring edge. Each chosen point is within \((6+40/c)r\) of one of the fixed edge's two endpoints. The chosen points are mutually \(r/2\)-separated, by their private coordinates. About each endpoint, halve the open ball of radius \((7+40/c)r\) exactly \(n\) times. Each resulting ball has diameter strictly less than \(r/2\) between any two of its points, so contains at most one witness. This proves the degree bound. Greedily color the graph and encode its colors by \(L\) sign bits.

The key to reuse is the height cutoff
\[
\beta_j(h)=\max\{0,\min(r/4,\ h-r/4,\ 4r-h)\}.
\]
It equals \(r/4\) on \([r/2,2r]\), is 1-Lipschitz, and is at most \(h/2\). For each bit and residue \(a\bmod4\), sum the signed \(\beta_j(h_x)\) for \(j\equiv a\bmod4\), using the bit of \(x\)'s edge at scale \(j\). Set the value to zero at vertices. The positive supports \((r/4,4r)\) in one residue are disjoint. On a fixed edge the resulting function is 1-Lipschitz in height: between distinct supports it passes through zero, regardless of the signs. On distinct edges its gap is at most \((h_x+h_y)/2\le d(x,y)\).

Now choose \(r\le H<2r\). Both heights of the remaining pair lie on the plateau and \(d<40r/c\), so its edge labels conflict. An opposite bit gives gap \(r/2>H/4>cd/80\). This finishes the construction. Orient each demand in the increasing direction of a witnessing coordinate \(F\). For a monochromatic cycle the return charge is exact, with no multiplicity loss:
\[
(c/80)\sum_i d(p_i,q_i)
\le \sum_i(F(q_i)-F(p_i))
=\sum_i(F(q_i)-F(p_{i+1}))
\le\sum_i d(q_i,p_{i+1}).
\]

Collinear vertices give the stated special case by \(m=c=1\) and \(n=8\). The rule therefore resolves **cross-edge interference given a vertex coloring**. It does not construct that vertex coloring on a general Hilbert core: in the net graph from the log, the level-zero vertices already contain the original finite set. This is the remaining obstruction to using the extension to prove `answer_P`.
