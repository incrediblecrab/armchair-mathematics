REPORT:

**No counterexample exists in the proposed family.** Every admissible integral dodecahedron expansion, including those with zero lengths, has \(\chi_f\le 7/3\). The decisive computation was a finite density certificate: a smallest obstruction would have to satisfy \(\chi_f\le 44/19<7/3\). The \(44/19\) bound applies to the reduced obstruction, not necessarily to every expansion.

The direct parity tests found no failure: all 2,265 vertices of the all-odd relaxation passed, in 28 symmetry orbits. With exactly four or six even edges, respectively, all 703,380 and 14,635,550 admissible labeled integral assignments were certified. The following argument covers the remaining integral cases without assuming that every vertex of their real relaxations passes.

**Reduction.** Subdivision preserves face count, and contraction and parallel-edge suppression cannot increase it. Thus it suffices to exclude a simple plane counterexample of odd girth at least nine with at most twelve faces. Choose one with the fewest vertices. It is 2-connected: colorings of blocks can be scaled to a common \((7q:3q)\) palette and permuted to agree at a cut vertex.

Two reductions preserve the bound:

- **Delete a long ear.** Starting at the triple \(\{1,2,3\}\), I computed the sets reachable by successively taking disjoint triples in \([7]\). At both length six and length seven, **all 35 triples** are reachable. This also works for \((7q:3q)\): partition the palette into \(q\) seven-color blocks with three colors of each endpoint set in each block. This is possible by distributing the endpoint intersection into block sizes \(c_i\in\{0,1,2,3\}\), then putting \(3-c_i\) colors exclusive to each endpoint and \(1+c_i\) colors of neither endpoint in block \(i\). Hence a path of length six or seven with degree-two internal vertices cannot occur in the smallest obstruction.
- **Fold a non-nine face.** Identifying the endpoints of two consecutive facial edges is safe unless those edges lie on a nine-cycle: an odd path preventing the fold must have length seven. The fold reduces the vertex count without increasing the face count after parallel edges are suppressed. To see that some fold is safe on a face of length \(m\ne9\), suppose every consecutive pair is protected. Take a longest rim segment \(v_0,\ldots,v_t\) on a nine-cycle, so \(2\le t\le8\). If \(t=m-1\), then \(m\) is even and the remaining rim edge closes an odd walk of length \(10-t<9\). Otherwise the complementary path of length \(9-t\) and the protecting path of length seven for \(v_{t-1},v_t,v_{t+1}\) have alternating endpoints, so they meet. At a meeting point split their lengths as \(a+c=9-t\) and \(b+d=7\), measured from \(v_0\) and \(v_{t-1}\), respectively. The closed walks of lengths \(a+b+t-1,c+d+1\) sum to 16, so both must be even. Those of lengths \(a+d+t+1,b+c+1\) are therefore odd and sum to 18, so both are nine-cycles. The first extends the protected segment, a contradiction.

**Exact density certificate.** The reduced obstruction now has an even number \(f\le12\) of faces, all of length nine. Take a connected subgraph \(J\) of minimum degree at least two attaining its maximum average degree; discarding leaves cannot decrease an average degree of at least two. A face of \(J\) containing \(r\) original faces has perimeter \(d\equiv r\pmod2\). An odd perimeter is at least nine, and an even perimeter is at least four.

The decisive case is \(r=2\). If \(v\) vertices and \(e\) edges were omitted inside that face, Euler’s formula gives \(e=v+1\). The omitted edges form one ear: 2-connectivity requires at least two boundary attachments if there are interior vertices, and their minimum degree of two leaves at most \(2e-2v=2\) attachment ends. Thus there are exactly two, with every interior vertex of degree two. If there are no interior vertices, the omitted edge is itself an ear. Its length is \((18-d)/2\), so \(d=4\) or \(6\) would give precisely a removable ear. Consequently the certified perimeter lower bounds are
\[
D(r)=
\begin{cases}
9 & r\text{ odd},\\
8 & r=2,\\
4 & r\ge4\text{ even}.
\end{cases}
\]

I enumerated every partition \(r_1+\cdots+r_h=f\) with \(h\ge2\). Putting \(m_0=\tfrac12\sum_iD(r_i)\), Euler’s formula bounds the average degree of \(J\) by \(2m_0/(m_0-h+2)\), since this ratio is nonincreasing in the edge count.

| Original faces \(f\) | Partitions tested | Maximum density bound |
|---:|---:|---:|
| 2 | 1 | \(2\) |
| 4 | 4 | \(9/4\) |
| 6 | 10 | \(54/23\) |
| 8 | 21 | \(12/5\) |
| 10 | 41 | \(90/37\) |
| 12 | 76 | \(27/11\) |

The maximum in every row occurs at the all-singleton partition. The paper’s Theorem 1 and planar integrality therefore give the supposed smallest obstruction
\[
\chi_f\le\frac{36}{18-27/11}=\frac{44}{19}<\frac73,
\]
a contradiction. This excludes the dodecahedron family as a source of counterexamples; it does not settle Conjecture 1 in general.
