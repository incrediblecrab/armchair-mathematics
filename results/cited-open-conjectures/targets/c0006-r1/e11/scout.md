I don’t know a pre-paper result that settles any of the three parameters, and I have no counterexample. The strongest reduction I can certify is at **\((4,9)\): both proposed hosts force a blue \(\mathrm{AP}_9\) unless the linear cut splits one of the seven original cycle-edge packets.** This does not depend on red-cycle avoidance.

1. **\((4,9)\): line graphs and Kneser graphs.** The blue type graph is a line graph; the red type graph is an induced subgraph of the classical disjoint-pair graph \(KG(7,2)\). The useful obstruction comes from the seven original edge types, each of multiplicity at least three. If all seven packets are intact, let \(H\) be the last of them. Its two neighbours along the original 7-cycle occur earlier, say in packet order \(P<Q<H\). Select three copies from each. On those nine vertices the exact \(\mathrm{AP}_9\) traversal has packet sequence
   \[
   P,H,P,H,P,H,Q,Q,Q.
   \]
   Every transition is blue: \(H\) meets both other types, and parallel copies meet each other. This rules out every packet-boundary cut and every cut leaving the seven original packets intact. Even when one original packet is split, the other six form a path in cycle order: **no internal packet of that path may occur later than both its neighbours**, by the same certificate.

2. **\((3,12)\): maximal triangle-free generation and \(C_5\) blow-ups.** McKay’s *Isomorph-free exhaustive generation* (1998) gives a classical alternative to rooting an ordered SAT instance: generate saturated red graphs up to isomorphism, then search vertex orders modulo each graph’s automorphisms. Saturation is valid because turning a blue edge red cannot create a blue path. A concrete test family is the independent-set blow-up of a red \(C_5\) with cyclic part sizes \((6,6,5,5,5)\). It is maximal triangle-free and has **146 red edges, maximum degree 11, and independence number 11**; the two size-six parts are red-adjacent. It therefore passes the stated numerical filters without establishing avoidance. In fact, its five parts **cannot all be consecutive**: let \(H\) be the last part and \(P<Q\) its two blue-neighbour parts. Select \(5,2,5\) vertices from \(P,Q,H\), respectively. The \(\mathrm{AP}_{12}\) traversal is \((P,H)^5,Q,Q\), entirely blue. An order search on this family needs interleavings.

3. **\((9,4)\): forbidden ordered matrices and exact path counts.** The classical framework is Füredi–Hajnal’s *Davenport–Schinzel theory of matrices* (1992). Here no extremal estimate is needed: the **exact** blue \(\mathrm{AP}_4\) count is
   \[
   \sum_{\substack{b<d\\bd\text{ blue}}}
   \#\{a<b:ad\text{ blue}\}\,
   \#\{b<c<d:bc\text{ blue}\}.
   \]
   Each copy has a unique middle traversal edge \(db\). For the decagon search there is also a useful forced constraint: whenever a nonanchor \(x\) lies on the clockwise arc from \(A_i\) to \(A_{i+3}\), at least one of \(A_ix,xA_{i+3}\) must be blue. Otherwise replacing \(A_{i+1},A_{i+2}\) by \(x\) gives a red monotone 9-cycle. This gives **three disjoint blue-pair requirements per nonanchor**, including across the linear cut. For independent verification, if \(D\) is the strictly upper-triangular red adjacency matrix, the exact red \(\mathrm{MC}_9\) count is \(\sum_{i<j}D_{ij}(D^8)_{ij}\) over the integers: each copy is counted once by its least and greatest vertices.
