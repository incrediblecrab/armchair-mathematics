REPORT:
No counterexample was found. At \(k=3\), the **exact maximum** fractional chromatic number among eligible subdivisions obtained by varying the five lengths on any two adjacent faces of the reference icosahedron is \(30/13\). That is **\(1/39\) below** \(7/3\). The same exact maximum holds when any three edges, not necessarily adjacent, may change length or parity.

The adjacent-face search covered all 30 face pairs and all lengths \(1,\ldots,10\): 1,513,085 eligible profiles counted by face pair. Within each parity pattern, lengthening a path by two preserves a coloring, so only 3,209 coordinatewise minimal profiles needed checking. All admitted verified \((7:3)\)-colorings. Exact rational terminal-mask laws gave the sharper \(30/13\) upper bound throughout. This bound also survives arbitrary even lengthenings outside the chosen patch.

The reference profile attains the maximum. In lexicographic edge order of `nx.icosahedral_graph()` (smaller endpoint first, zero-based indices), its lengths are
\[
(2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3).
\]
Its expanded graph is planar and has odd girth exactly 9. Give weight 1 to every terminal except 0 and 3, and to every internal vertex on edges \(\{5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29\}\); give all other vertices weight 0. Enumerating all 4,096 terminal masks and maximizing independently on each remaining path gives **\(W=30,\ A=13\)**. A matching exact coloring gives \(\chi_f=30/13\), or \(T=15/2\). Thus the strict counterexample test gives \(3W-7A=-1\), not a violation.

With **all 30 lengths free**, 6,821 distinct profiles were priced exactly across all 32 parity patterns on the chosen adjacent-face pair. The search found 1,050 different dual supports but no \(T<15/2\); a counterexample needs \(T<7\). The unrestricted separator MILPs timed out, so their optima remain unresolved. The hypothesis is ruled out in the exhaustive neighborhoods and looks unpromising in the broader search, but neither arbitrary icosahedron subdivisions nor the conjecture as a whole are settled.
