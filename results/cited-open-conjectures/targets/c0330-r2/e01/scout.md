**The 54-edge seed-and-cycle family is ruled out without enumeration.** A classical weak-saturation bound also rules out the entire two-layer search at \((s,k,n)=(7,4,18)\). I have no certified counterexample. The following are deductions from the definitions using pre-existing techniques, not claims that the cited works settled these cases.

**1. Seed and cycle: use the degree required of a center.** Add a diagonal of the \(C_4\). Every cycle vertex still has degree at most \(7\), whereas each center of \(K_4\vee P_6\) needs degree \(9\). Thus all four centers must form a set \(Q\) in the seed. Any cycle vertex in their common neighborhood has exactly \(Q\) as its four seed neighbors. Consequently, in that common neighborhood there is **no edge from a cycle vertex to a seed vertex**. If the original host was copy-free, a new copy must use the diagonal, so its \(P_6\) must use the diagonal. That path is confined to four cycle vertices, a contradiction.

**2. One vertex outside: generate only complements with exactly 7 or 11 edges.** The relevant patterns are \(\overline{P_4}\cong P_4\) and \(\overline{P_5}\cong\) the house graph. McKay’s *Isomorph-free exhaustive generation* (1998) gives a standard technique for generating candidates up to isomorphism. There is a sharper edge filter than the proposed thresholds.

Write \(b=|E(\overline{P_k})|\), so \(b=3\) or \(6\). For each edge \(ab\) of a critical complement \(F\), its witness \(z\notin\{a,b\}\) satisfies
\[
|E(F)|-1-d_F(z)\le b,\qquad \Delta(F-ab-z)\le k-2.
\]
Testing an edge at each vertex gives \(\Delta(F)\le k\), hence \(|E(F)|\le b+k+1\). Equality is impossible: it would make every witness have degree \(k\). Every degree-\(k\) vertex other than the witness must then be an endpoint of the tested edge **and adjacent to the witness**, or its degree would not drop by two. Testing an edge at a witness therefore gives an adjacent pair of degree-\(k\) vertices; testing that pair forces a third. But for every tested edge, all three must lie among its two endpoints and its witness. Every edge would thus join two of those three vertices, contradicting degree \(k\ge4\). So \(|E(F)|\le b+k\), exactly the strict-counterexample threshold in both slices.

**3. Cyclic bicirculants: apply clique weak saturation before testing masks.** The useful literature result is the classical clique weak-saturation theorem of Lovász, proving Bollobás’s conjecture: completing a graph to \(K_n\) by edges that each create a \(K_{s+2}\) requires at least \(L(n)=sn-\binom{s+1}{2}\) initial edges. For a \(K_s\vee P_k\)-saturated host, this gives the stronger filter
\[
|E(G)|\ge L(n)+k-2.
\]
Indeed, choose a missing-edge witness on \(U\), where \(|U|=s+k\). Already \(G[U]\) has at least \(L(s+k)+k-2\) edges. Replace it by \(K_s\vee\overline K_k\), saving at least \(k-2\) edges. Complete \(U\) first, creating a \(K_{s+2}\) at each addition. The result contains \(G\), and every remaining missing edge creates a \(K_{s+2}\), since every edge of \(K_s\vee P_k\) lies in one. The theorem applies to the graph **after** the saving.

Combining this lower bound with the strict \(P_4\) budget and the translation-orbit sizes gives the **only candidate edge counts** below. Intralayer antipodal edges have orbit size \(h/2\) for even \(h\); all other edge orbits have size \(h\).

| \(s\) | \(h=9\) | \(h=10\) | \(h=11\) |
|---|---:|---:|---:|
| 5 | 81 | 90 | 99 |
| 7 | none | 115 | 132 |

For the surviving counts, the exact base test is especially simple: every \(s\)-clique’s common neighborhood must have only stars, triangles, and isolated vertices as components. These are precisely the connected possibilities with no **ordinary**, rather than induced, \(P_4\). The classical path-saturation reference is Kászonyi and Tuza, *Saturated graphs with minimal number of edges* (1986); the odd-order comparator here is a triangle plus a matching.
