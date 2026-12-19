REPORT:

No counterexample. The proposed support theorem holds: for **every simple cubic skeleton** \(H\), the blocks without a radius-3 vertex are exactly the sets \(I\) that are independent in \(H\) and contain no full neighbourhood \(N_H(v)\). In particular, \(I=\varnothing\) always works. Changing the skeleton alone cannot produce a counterexample.

**Exact local certificate.** Write \(A,B\) for the radius-2 and radius-3 classes. Enumerating all \(4^9\) assignments on \(U\) gave the following complete list of counts:

| \((|A|,|B|)\) in one block | Labelled colourings |
|---|---:|
| \((1,1)\) | 48 |
| \((2,1)\) | 18 |
| \((3,0)\) | 2 |
| \((3,1)\) | 12 |

Both \(B\)-free colourings put \(A\) on all three ports. Thus two \(B\)-free blocks cannot be adjacent. Nor can they surround a block: every vertex of that block would be within distance two of an external \(A\), yet every local colouring requires an \(A\).

**Why the converse holds.** Orient \(H-I\) with in- and out-degrees differing by at most one, assigning opposite low bits at the ends of each oriented edge. The local computation checked all 18 balanced port inputs. Each extends to a mixed triple whose majority includes a port facing \(H-I\). Giving each rim vertex the bit opposite its port leaves two disjoint conflicting rim edges. One can be repaired with \(A\) at a type facing \(H-I\); the other offers either majority port type for \(B\). Each block therefore offers two distinct skeleton edges for \(B\), and each edge is offered at most twice. Hall’s theorem gives distinct choices. All 32 compatible ordered seam-profile pairs passed the exact distance check. A path crossing two distinct seams has length at least five, so no radius-3 conflict was omitted.

**Sharp family profile.** In \(H_k\), the \(6k\) disjoint triangles contribute at most \(6k\) members of \(I\), and the hub with its three subdivision neighbours contributes at most two. Taking the forward horizontal incidence in each triangle and two subdivision vertices attains \(6k+2\); every subset still qualifies. Thus, for \(m=18k+4\) and every \(k\ge3\),
\[
|B|\in\{12k+2,\ldots,m\},\qquad
\min_{|B|=b}(|A|+|B|)=3m-b.
\]
The lower bound follows from the local table; the construction attains it with one \(A\) and one \(B\) in each block outside \(I\).

All 207 budgets for \(k=3,4,5,8,12\) were checked directly using distances in the intact expanded graphs. At \(k=3\), the 522-vertex graph needs at least 38 vertices of \(B\), and 38 suffice with 136 total high vertices. The linear demand for \(B\) is real, but it never becomes unrestricted failure. This rules out the proposed counterexample mechanism, not the general conjecture.
