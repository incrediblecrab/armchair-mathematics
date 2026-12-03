REPORT:

**No counterexample found.** For these \(K_4\)-free extensions the core triangle forces \(\omega=3\), so a violation requires \(R=9s^+/(4n^2)>1\). The closest result in the alternating edge-and-weight search over 8–16 types was at 16 types and \(n=1920\): the maximum tested there satisfied
\[
\frac{99895700}{10^8}\le R_{\max}\le\frac{99895703}{10^8}<1.
\]
The hypothesis looks unpromising, but unrestricted extensions and weights are not ruled out.

**Exhaustive results.** In each domain below, every admissible extension edge set and every ordered positive integer weight vector was covered, using symmetry only to reduce the template enumeration.

| Types | Orders \(n\) | Labeled graph–weight pairs covered | Exact enclosure for \(10^7\max R\) |
|---:|---:|---:|---:|
| 8 | 8–26 | 110,921,525 | \([9221026,9221027]\) |
| 9 | 9–20 | 1,571,097,840 | \([8994793,8994794]\) |
| 10 | 10–16 | 18,112,654,560 | \([8801442,8801443]\) |

These are rational enclosures, not rounded eigenvalue estimates. Positive Gram witnesses gave the lower bounds. For the upper bounds, a rational PSD Gram matrix \(Y\) on the types, repeated over the bags, gives
\[
s^+\le \|A_{\rm blowup}+Y_{\rm blowup}\|_F^2
=\sum_{i,j}w_iw_j(A_{ij}+Y_{ij})^2.
\]
Thus failure to find a lower witness was **not** counted as evidence that an individual graph passed.

**An all-weight exclusion.** Of the labeled extensions on 8, 9 and 10 types, respectively \(57/71\), \(5854/9354\) and \(1057036/2261820\) admit a homomorphism back to the core fixing its seven vertices. For every such template, complete the edges between bags mapped to adjacent core vertices, and let \(b\) be the smallest of the seven merged bag sizes. Removing that bag leaves a 3-colorable graph \(H\), even before completion. Interlacing and the coloring bound give \(9s^+\le18m-6m_H=12m+6(m-m_H)\). This **upper bound**, unlike \(s^+\) itself, is monotone under the completion. Writing \(y=n-7b\), the completed graph has \(m\le14b^2+4by+y^2/3\) and \(m-m_H\le b(4b+y)\), giving
\[
4n^2-9s^+\ge 2b(n-5b)>0.
\]

**Why near-equality is not a hit.** Even outside the homomorphic cases, concentrating at least \(4n/5\) vertices on the three bags of *any* seed triangle cannot violate (3). Let \(M\) be their total mass, \(U\) the outside mass seeing two seed types, and \(B\) the outside mass seeing at most one. For adjacency rows \(c_i\in\{0,1\}^3\) into the seed and \(d_i=\sum c_i\), the PSD witness \(Y_{ij}=c_i\cdot c_j-d_id_j/3\) gives, by exact enumeration of the row pairs allowed by \(K_4\)-freeness,
\[
4n^2-9s^+\ge 6MB-24UB-21B^2.
\]
When \(M\ge4(U+B)\), this is at least \(3B^2\). Thus a counterexample in the proposed family would need a more dispersed weight vector, not merely larger bags along this near-equality direction.
