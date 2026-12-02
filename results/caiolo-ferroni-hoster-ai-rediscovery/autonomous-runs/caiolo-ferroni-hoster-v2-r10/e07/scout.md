I don’t know a pre-existing counterexample, and none of the three constructions is a certificate without an evaluated polynomial. The strongest first test is the hypergraphic one: the same eight evaluations can reveal a direction in which a counterexample **must** occur, not just suggest multiplicities to sample.

1. **Hypergraphic matroids — Lorea; Frank, Király and Kriesell.** A useful independent rank formula is
   \[
   r(A)=\min_{\pi}\bigl(|V|-|\pi|+e_A(\pi)\bigr),
   \]
   where \(\pi\) ranges over vertex partitions and \(e_A(\pi)\) counts hyperedges meeting multiple blocks, **with multiplicity**. In particular, two copies of a triple have rank two and span all further copies; they are not parallel matroid elements. For either template, write the proposed multiaffine gamma polynomial as
   \[
   G(2+u_1,2+u_2,2+u_3)=\sum_{S\subseteq[3]}D_S\prod_{i\in S}u_i .
   \]
   Test the eight finite-difference polynomials \(D_S\) themselves. Setting \(u_i=t\) for \(i\in S\) and zero otherwise gives \(t^{-|S|}G\to D_S\). If a \(D_S\) has a nonreal zero, root continuity guarantees failure for all sufficiently large integer \(t\) on that explicit ray. One still needs a finite \(t\) and an exact certificate. In the other direction, the classical common-interlacing criterion can certify real-rootedness throughout the template if the nonzero \(D_S\) have the same degree, positive leading coefficients, and a common interlacer.

2. **Pappus/non-Pappus — circuit-hyperplane relaxation and series extension, as in Oxley’s *Matroid Theory*.** Relaxing \(789\) gives the non-Pappus matroid. Parallel expansion before duality is series expansion afterward; it is the **unexpanded** pair that differs by a single circuit-hyperplane relaxation. There is an exact search reduction: simultaneously permute \(1,2,3\) and their partners \(4,5,6\). The listed incidences induce the action on \(7,8,9\) corresponding to the pairs \(12,13,23\), respectively. This realizes every permutation of the three variable classes in **both** matroids. Thus the proposed grid has only **10 unordered triples** to evaluate per matroid, with the other orders available as consistency checks.

3. **Gain-graph lifts — Zaslavsky’s *Biased graphs. II. The three matroids*.** The relevant distinction is that the lift rank adds one if **any** component is unbalanced; frame rank adds one **per** unbalanced component. The two disjoint square perimeters therefore give an immediate implementation check: lift rank \(7\), frame rank \(8\). Gain switching also explains the five-parameter search: the six zero-gain face edges and the zero-gain rung form a spanning tree. Of the seven remaining gains, two are fixed by the prescribed oriented face sums. When deduplicating by graph symmetry, compare the balanced cycles or switch back to that tree normalization; raw gain tuples need not agree.

**Exact certificate check for all three.** There is a short recurrence directly from the supplied definitions that avoids both flag enumeration and explicit Möbius tables. Put \(Z=\zeta^{\mathrm{sgn}}\) and \(X=Z^{\mathrm{rev}}\). The twisted kernel is \(X^{-1}Z\), so the defining inverse gives \((Z-xX)H^*=(1-x)X\). Consequently, with \(h(F)=H^*_{F,\hat1}\), \(d(F,U)=r(U)-r(F)\), and \([j]_x=1+\cdots+x^{j-1}\), compute downward by
\[
h(F)=(-x)^{d(F,\hat1)}
-\sum_{F<U\le\hat1}(-1)^{d(F,U)}[d(F,U)+1]_x\,h(U).
\]
This gives \(h(\hat1)=1\) and the desired polynomial at \(F=\hat0\). For any candidate, reporting that integer polynomial and a Sturm count **below the degree of its square-free part** would certify nonreal zeros without relying on numerical root estimates.
