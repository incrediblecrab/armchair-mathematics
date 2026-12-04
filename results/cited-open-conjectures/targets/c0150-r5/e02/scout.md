I don’t know a certified counterexample to Conjecture 2.11. A useful common filter is that **all three proposed mechanisms force the candidate trees to be adjacency-cospectral**. This gives an exact way to discard pairs before computing stable specializations. It is not a necessary condition for an arbitrary stable collision.

1. **The \(K\)-multiple search: use matching polynomials and restricted \(U\)-polynomials.** In Stanley’s power-sum expansion, setting \(p_1=t,\ p_2=1,\ p_j=0\) for \(j\ge3\) leaves exactly the edge subsets that are matchings. On a tree the result is the adjacency characteristic polynomial \(\phi_T(t)\). Since this assignment kills \(K\), a proposed pair must have equal \(\phi_T\). For the degree-\(\{1,3\}\) completion of a core \(H\), eliminating the pendant vertices gives a filter computed directly on the core:
   \[
   \phi_T(t)=t^2\det\!\big((t^2-3)I+D_H-tA_H\big),
   \]
   where \(D_H,A_H\) are its degree and adjacency matrices. A second filter comes from Noble and Welsh’s \(U\)-polynomial viewpoint: **every cut profile through three deleted edges must agree**. Indeed, each monomial of \(K\) has four factors, and at orders greater than nine its homogeneous multiplier has no constant term. Aliste-Prieto, de Mier and Zamora’s constructions of trees with equal restricted \(U\)-polynomials, related to the Prouhet–Tarry–Escott problem, are relevant sources of small-cut agreement; that agreement alone gives neither the degree restriction nor divisibility by \(K\).

2. **The graft search: look for *pseudosimilar vertices*.** This is the classical term for inequivalent \(u,v\) with \(H-u\cong H-v\); Kirkpatrick, Klawe and Corneil studied them specifically in trees. Schwenk’s limb-replacement method explains exactly what this buys. Joining \(u\) to the root \(r\) of \(R\) by a bridge gives adjacency characteristic polynomial
   \[
   \phi_H\phi_R-\phi_{H-u}\phi_{R-r}.
   \]
   Thus *every* common probe gives adjacency-cospectral grafts, and matching counts cannot separate them. There is also a useful limit on the proposed explanation: the rooted \(U\)-polynomial distinguishes rooted trees, so inequivalent roots cannot have identical full rooted forest polynomials **before** specialization. Cancellation after stable specialization, or after applying one particular probe, remains possible.

3. **The subdivision search: use Laplacian-cospectral bases, not merely adjacency-cospectral limbs.** There is an exact check for every decoration parameter. If the base has \(m\) vertices and nonzero Laplacian eigenvalues \(\lambda_2,\ldots,\lambda_m\), the decorated tree has adjacency characteristic polynomial
   \[
   t^{\,1+r(m-1)}\prod_{i=2}^{m}(t^2-r-\lambda_i).
   \]
   Indeed, with the midpoints on one side of the bipartition, their incidence block has Gram matrix \(N^\mathsf TN+rI\), where \(N\) is the unsigned incidence matrix of the base. This explains why all matching counts agree for the **fully decorated** trees and why nonmatching forest components are the place to look for separation.

For a surviving nonisomorphic pair of order \(n\), the decisive certificate is equality in \(\mathbb Z[q]\) of the two numerators
\[
\sum_{A\subseteq E(T)}(-1)^{|A|}
\frac{\prod_{j=1}^{n}(1-q^j)}
     {\prod_{C\in\operatorname{comp}(V,A)}(1-q^{|C|})}.
\]
This follows directly by inclusion–exclusion on monochromatic edges. None of the cited cospectral or restricted-cut constructions, by itself, establishes that equality.
