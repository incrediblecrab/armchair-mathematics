I don’t know a pre-paper counterexample. One tempting candidate can be ruled out exactly: **joining two edge-subdivided Petersen graphs at their subdivision vertices gives a colourable graph**. Here are the controls and classical search techniques I would use for each hypothesis.

1. **Small diameter: use Petersen as a certified negative control and the pentagonal prism as a positive one.** Write Petersen as \(KG(5,2)\), abbreviating \(\{i,j\}\) by \(ij\). Its diameter is two, so each of the 2- and 3-packing classes has at most one vertex. Up to relabelling, any two deleted vertices are either \(12,34\) or \(12,13\). The same residual odd cycle certifies failure in both cases:
   \[
   14-23-15-24-35-14.
   \]
   In contrast, in the pentagonal prism put the ends of one rung in the two singleton classes; the remainder is a bipartite ladder. For exhaustive generation, Meringer’s `genreg` or McKay’s `geng` are established choices. For fixed \(z\), Bron–Kerbosch on \(\overline{G^2}-z\) enumerates exactly the maximal candidate 2-packings; squaring **before** deleting \(z\) preserves the required distances. A negative search through 18 would not by itself exhaust this hypothesis: the elementary diameter-three Moore bound is \(1+3+6+12=22\).

2. **Bridges: use the subdivided Petersen lobe to check the rooted tables.** Subdivide \(12-34\) by a root \(r\). An explicit colouring, in class order \((1,1,2,3)\), is
   \[
   \{12,34,23,24\},\qquad \{r,15,25,35,45\},\qquad \{13\},\qquad \{14\}.
   \]
   The first class is independent because \(12-34\) was subdivided; the non-root vertices of the second all contain \(5\), and neither neighbour of \(r\) is in that class. Both singleton vertices are at distance **three** from \(r\). On joining two copies, swap the independent-class names in the second copy. The bridge then has differently coloured ends, and the same-colour singleton vertices across it are at distance \(3+1+3=7\). Thus a rooted-table implementation should report this pair compatible, not merely report each lobe feasible in isolation.

3. **Covers: use generalized Petersen graphs and ordinary voltage-graph reduction.** The classical family \(G(5p,2)\) gives explicit connected cyclic \(p\)-covers by reducing indices modulo five: its edges are \(u_i u_{i+1},u_i v_i,v_i v_{i+2}\). The pentagons \(u_i-u_{i+1}-u_{i+2}-v_{i+2}-v_i-u_i\) survive for both proposed parameters; \(p=2\) gives the dodecahedral graph. For a contrasting positive control, the canonical bipartite double cover of Petersen is the Desargues graph, colourable using just the two independent classes. In the full voltage search, sheet negation identifies each ternary assignment with its negative, leaving \(63+728/2=427\) assignments before base automorphisms. **For \(p=3\), a nonzero-voltage pentagon still supplies an odd-cycle clause:** it lifts to one simple 15-cycle rather than three pentagons. Those clauses can be included from the start without assuming a deck-invariant colouring.

These certificates check specific cases, not the conjecture. I have no basis from memory to say the quoted statement is false.
