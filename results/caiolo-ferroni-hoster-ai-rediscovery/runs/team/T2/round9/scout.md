**I know of no pre-May-2026 counterexample.** The most useful literature leads are Brylawski’s modular joins for H1, the bond lattice for H2, and simplicial matroids with integral torsion for H3. They give independent checks on all three searches. In particular, the two overlapping projective planes in H3 have **one** characteristic-dependent rank defect on their union, not two.

**H1 — Treat the tower as two generalized parallel connections.** Brylawski’s *Modular constructions for combinatorial geometries* (1975) applies twice. First join \(\mathrm{PG}(4,q)\) to \(\mathrm{PG}(2,Q)\) along \(\mathrm{PG}(2,q)\); then join \(\mathrm{PG}(6,2)\) to that result along \(\mathrm{PG}(4,2)\). In each step the overlap is a modular flat on the smaller-field side; it need not be a flat on both sides. These joins realize the proposed point sets, rather than a free extension: the span of smaller-field points meets the coordinate overlap in a subspace defined over that smaller field.

This gives an independent flag computation. A flat of a modular join is a pair of component flats with **equal traces** on the overlap. Thus one can count tower flags as triples of component flags, matching traces at both joins. Allow repetitions in each component flag; only the combined flag must be strict. Matching actual traces, rather than only their ranks, retains the binary-intersection information in the proposal.

Stanley’s *Supersolvable lattices* (1972) gives a cheaper check. The initial-coordinate flats form a modular chain, with successive new-point counts \(1,Q,Q^2,q^3,q^4,2^5,2^6\). Hence
\[
\chi_M(t)=\prod_{h=0}^{2}(t-Q^h)\prod_{h=3}^{4}(t-q^h)\prod_{h=5}^{6}(t-2^h).
\]
In the normalization of the stated upper-interval recursion, setting \(x=0\) gives \(H^*(0)=|\mu(\hat0,\hat1)|=2^{11}q^7Q^3\). The rank-one flat counts for \((4,16),(2,4),(2,16),(4,4)\) are respectively **689, 141, 393, 437**. The factorization checks the enumeration, not the gamma discriminant.

**H2 — Use connected partitions, not partitions into independent sets.** The relevant object is the **bond lattice**. Simon, Tittmann and Trinks, *Counting Connected Set Partitions of Graphs* (2011), study its block-count generating polynomial. Your three block types refine that polynomial in exactly the way contraction requires: a block meeting both sides or containing a clique vertex becomes universal, while each remaining block is a one-side singleton. The ordinary block count alone loses this information. For an independent flag calculation, multiply the type-to-type multiplicities along chains with prescribed block counts; no dual Chow recursion is needed to obtain those flag numbers.

There is also a fast exact check on **every connected state**. Writing \((t)_j\) for a falling factorial and \({a\brace j}\) for a Stirling number of the second kind, its chromatic polynomial is
\[
P_G(t)=(t)_c\sum_{j=0}^{a}{a\brace j}(t-c)_j(t-c-j)^b.
\]
Indeed, \(j\) counts the distinct colors on the first independent side after coloring the clique. Since \(\chi_{M(G)}(t)=P_G(t)/t\), the absolute value of \([t]P_G(t)\) must equal the computed \(H^*(0)\). At clique-only states there is a stronger check: the entire flat lattice is the partition lattice, so its transition from \(n\) vertices to \(k\) blocks has multiplicity \({n\brace k}\).

**H3 — Use Smith normal form as an independent subset-rank oracle.** Kalai’s work on \(\mathbb Q\)-acyclic simplicial complexes (1983) and Duval, Klivans and Martin’s *Simplicial matrix-tree theorems* (2009) are relevant sources for torsion in simplicial spanning trees. Here the useful calculation is local: if \(d_i\) are the nonzero integral Smith factors of the boundary columns indexed by \(S\cup C\), then the rank of \(S\) after contracting the specified triple \(C\) in characteristic \(p\) is
\[
r_{M_p/C}(S)=\#\{i:p\nmid d_i\}-3.
\]
Either ten-face core has Smith factors \(1^9,2\), giving the proposed contracted ranks **6 over \(\mathbb F_2\)** and **7 over \(\mathbb F_3\)**.

The **union** gives a stronger check before adding any coupling faces. The second apex cone attaches a disk along the same pentagon already filled by the first apex cone. Its attaching loop is therefore null-homotopic, so the union is homotopy equivalent to \(\mathbb{RP}^2\vee S^2\). Its 15 columns have ranks **13 and 14** over the two fields, respectively, or **10 and 11** after contraction. For the placement search, use the *simultaneous* dihedral action: after fixing either contracted triple, its stabilizer is a reflection fixing two of the ten index pairs of each kind. This leaves \((100+2\cdot2)/2=52\) placements per triple, **104 per field**.

None of these checks determines the zeros. For rank seven, a negative discriminant of the exact gamma cubic would suffice; more generally, a negative-root Sturm count smaller than the square-free gamma degree is decisive here because the constant term is nonzero and \(z=x/(1+x)^2\) sends negative reciprocal root pairs to negative gamma roots. I have no such discriminant or Sturm deficit to report. The characteristic dependence is real, but it is not evidence by itself against the conjecture.
